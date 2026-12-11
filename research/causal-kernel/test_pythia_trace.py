import unittest
from math import erf, sqrt
import numpy as np
from pythia_trace import layernorm, rotate, causal_softmax, trace


class PythiaTraceTests(unittest.TestCase):
    def test_layernorm_and_rope(self):
        x=np.array([[1.,2.,3.,4.],[-1.,2.,1.,0.]])
        w=np.array([.5,2.,1.,3.])
        b=np.arange(4.)
        expected=np.array([[(v-row.mean())/sqrt(row.var()+1e-5)*wi+bi
                            for v,wi,bi in zip(row,w,b)] for row in x])
        np.testing.assert_allclose(layernorm(x,w,b,1e-5),expected,atol=1e-14)
        q=np.array([[[1.,2.,3.,4.]],[[5.,6.,7.,8.]]])
        rotated=rotate(q,2,10000.)
        np.testing.assert_allclose(rotated[0],q[0],atol=1e-14)
        np.testing.assert_allclose(rotated[1,0],
                                   [5*np.cos(1)-6*np.sin(1),6*np.cos(1)+5*np.sin(1),7,8])
        np.testing.assert_allclose(np.linalg.norm(rotated,axis=-1),np.linalg.norm(q,axis=-1))

    def test_softmax_against_scalar_reference(self):
        rng=np.random.default_rng(42)
        q,k,v=[rng.normal(size=(5,2,4)) for _ in range(3)]
        ref=np.empty_like(v)
        for t in range(5):
            for h in range(2):
                score=np.array([q[t,h]@k[s,h]/2 for s in range(t+1)])
                weight=np.exp(score-max(score))
                ref[t,h]=sum(a*v[s,h] for s,a in enumerate(weight))/sum(weight)
        np.testing.assert_allclose(causal_softmax(q,k,v),ref,atol=1e-14)

    def test_two_layers_and_causal_prefix(self):
        rng=np.random.default_rng(43)
        cfg={'hidden_size':4,'num_attention_heads':1,'num_hidden_layers':2,
             'rotary_pct':.5,'rotary_emb_base':10000,'layer_norm_eps':1e-5,
             'intermediate_size':8,'vocab_size':7,'hidden_act':'gelu',
             'use_parallel_residual':True,'attention_bias':True,
             'rope_scaling':None}
        weights={'gpt_neox.embed_in.weight':rng.normal(size=(7,4))}
        for l in range(2):
            p=f'gpt_neox.layers.{l}.'
            for ln in ('input_layernorm','post_attention_layernorm'):
                weights[p+ln+'.weight']=rng.normal(size=4)
                weights[p+ln+'.bias']=rng.normal(size=4)
            for name,o,i in (('attention.query_key_value',12,4),('attention.dense',4,4),
                             ('mlp.dense_h_to_4h',8,4),('mlp.dense_4h_to_h',4,8)):
                weights[p+name+'.weight']=rng.normal(size=(o,i))
                weights[p+name+'.bias']=rng.normal(size=o)
        ids=[1,3,2,4,0]
        full=trace(weights,cfg,ids)
        prefix=trace(weights,cfg,ids[:3])
        self.assertEqual(full.shape,(2,3,5,1,4))
        np.testing.assert_allclose(full[:,:,:3],prefix,atol=1e-11)
        # Independent scalar first-layer token calculation and residual/MLP
        # calculation at t=0 (causal attention is exactly V there).
        x=weights['gpt_neox.embed_in.weight'][1]
        p='gpt_neox.layers.0.'
        def ln(row,name):
            return ((row-row.mean())/sqrt(row.var()+1e-5)*
                    weights[p+name+'.weight']+weights[p+name+'.bias'])
        def linear(row,name):
            return np.array([sum(a*b for a,b in zip(w,row))+bias
                             for w,bias in zip(weights[p+name+'.weight'],weights[p+name+'.bias'])])
        qkv=linear(ln(x,'input_layernorm'),'attention.query_key_value')
        np.testing.assert_allclose(full[0,:,0,0].ravel(),qkv,atol=1e-13)
        z=linear(ln(x,'post_attention_layernorm'),'mlp.dense_h_to_4h')
        gelu=np.array([.5*v*(1+erf(v/sqrt(2))) for v in z])
        x=x+linear(qkv[8:],'attention.dense')+linear(gelu,'mlp.dense_4h_to_h')
        p='gpt_neox.layers.1.'
        np.testing.assert_allclose(full[1,:,0,0].ravel(),
                                   linear(ln(x,'input_layernorm'),'attention.query_key_value'),atol=1e-12)
