"""Small independent FP64 GPT-NeoX reference for trained Q/K/V extraction.

Only the ordinary Pythia architecture with parallel residual, GELU, partial
RoPE, attention biases, no padding, and no cache is supported. This is not
Transformers inference parity certification or a new training implementation.
"""
from math import erf, sqrt
import numpy as np


def layernorm(x,weight,bias,eps):
    centered=x-x.mean(axis=-1,keepdims=True)
    return centered/np.sqrt(np.mean(centered**2,axis=-1,keepdims=True)+eps)*weight+bias


def rotate(x,d,base):
    if d==0:
        return x.copy()
    if not 0<d<=x.shape[-1] or d%2:
        raise ValueError('unsupported rotary dimension')
    phase=np.arange(len(x))[:,None]*base**(-np.arange(0,d,2)/d)[None,:]
    phase=np.concatenate((phase,phase),axis=-1)[:,None,:]
    t=x[...,:d]
    half=np.concatenate((-t[...,d//2:],t[...,:d//2]),axis=-1)
    return np.concatenate((t*np.cos(phase)+half*np.sin(phase),x[...,d:]),axis=-1)


def causal_softmax(q,k,v):
    scores=np.einsum('thd,shd->hts',q,k)/sqrt(q.shape[-1])
    mask=np.tri(len(q),dtype=bool)
    scores=np.where(mask,scores,-np.inf)
    p=np.exp(scores-scores.max(axis=-1,keepdims=True))
    p/=p.sum(axis=-1,keepdims=True)
    return np.einsum('hts,shd->thd',p,v)


def trace(weights,config,token_ids):
    if (config['hidden_act']!='gelu' or not config['use_parallel_residual']
            or not config['attention_bias'] or config['rope_scaling'] is not None):
        raise ValueError('unsupported model variant')
    h=config['num_attention_heads']
    d=config['hidden_size']//h
    if d*h!=config['hidden_size']:
        raise ValueError('invalid head dimension')
    ids=np.asarray(token_ids,dtype=np.int64)
    if ids.ndim!=1 or not len(ids) or np.any(ids<0) or np.any(ids>=config['vocab_size']):
        raise ValueError('invalid token IDs')
    if len(ids)>config.get('max_position_embeddings',len(ids)):
        raise ValueError('context exceeds model config')
    x=weights['gpt_neox.embed_in.weight'][ids].astype(np.float64)
    result=[]
    def ln(row,name):
        return layernorm(row,weights[name+'.weight'],weights[name+'.bias'],
                         config['layer_norm_eps'])
    def linear(row,name):
        return row@weights[name+'.weight'].astype(np.float64).T+weights[name+'.bias']
    for l in range(config['num_hidden_layers']):
        p=f'gpt_neox.layers.{l}.'
        qkv=linear(ln(x,p+'input_layernorm'),p+'attention.query_key_value')
        q,k,v=np.split(qkv.reshape(len(x),h,3*d),3,axis=-1)
        r=int(d*config['rotary_pct'])
        q=rotate(q,r,config['rotary_emb_base'])
        k=rotate(k,r,config['rotary_emb_base'])
        result.append(np.stack((q,k,v)))
        if l+1<config['num_hidden_layers']:
            att=linear(causal_softmax(q,k,v).reshape(len(x),h*d),p+'attention.dense')
            z=linear(ln(x,p+'post_attention_layernorm'),p+'mlp.dense_h_to_4h')
            z=.5*z*(1+np.vectorize(erf,otypes=[float])(z/sqrt(2)))
            x=x+att+linear(z,p+'mlp.dense_4h_to_h')
    output=np.stack(result)
    if not np.isfinite(output).all():
        raise FloatingPointError('nonfinite trace')
    return output
