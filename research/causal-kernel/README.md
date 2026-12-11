# Causal quadratic kernel convolution: independent CPU study (#266)

Generic stationary nonnegative envelope g, complex q,k in C^d, real values in R^m, epsilon>0. Define w_ts = |q_t^* k_s|^2 g(t-s) for s<=t and zero otherwise. Output is sum_s w_ts v_s / (epsilon + sum_s w_ts). This is not softmax or a reproduction of any unpublished architecture.

## Exact algebra

Let phi(x) consist of |x_i|^2, sqrt(2) Re(x_i conj(x_j)), and sqrt(2) Im(x_i conj(x_j)) for i<j. Then phi(q) dot phi(k) = tr(qq* kk*) = |q* k|^2. The real dimension is d^2, not 2d^2. For arbitrary complex inputs this feature dimension is minimal among exact finite separable representations: projectors of e_i, e_i+e_j, e_i+i e_j span the real Hermitian matrix space (subtract the diagonal projectors to obtain the independent off-diagonal basis). Their Gram matrix has rank d^2. Any exact factorization of the kernel on these states needs at least that rank. This is not a lower bound for arbitrary algorithms, special inputs or approximate features.

Augment v with a constant channel 1. Each feature/value product sequence is convolved with g using zero padding to at least 2T-1; contract with phi(q) and divide. Exact in arithmetic before rounding. Complexity O(T d^2 (m+1) log T) vs direct O(T^2(d+m)); not a claim for arbitrary softmax attention. For constant or exponential envelopes there may be cheaper recurrent alternatives; compare before claiming practical value.

Prior art: Luo et al., NeurIPS 2021 https://arxiv.org/abs/2106.12566 (kernelized RPE via Toeplitz FFT); Nauen et al., 2024 https://arxiv.org/abs/2403.02920 (TaylorShift quadratic feature lifting and crossover). The generic factorization is not claimed novel. Formal-source lookup: Repo Search request 97813295a26945759bb7f7ca8f9f2edd, DEGRADED 53/56, graph FOUND; CLRS.Chapter30.idft_pointwiseMul and dft_cyclicConvolution, clrs-lean revision 9352a92ba9b1d44ad1349f9e57ac31c858ec81b8, S3_InversionAndConvolution.lean. Context partial, no new Lean proof.

## Numerical boundary

Signed real feature contractions can cancel even though exact weights are nonnegative. Use heuristic floor 128 eps_machine * ||q_t||^2 sum_s||k_s||^2 max(g), and direct fallback for denominators at/below floor or nonfinite intermediate accumulation. This is not a certified error bound and uses full sequence scale; exact prefix invariance does not imply bitwise finite-precision prefix invariance. Test nearly orthogonal and zero-overlap states as well as random prefixes. No pairwise quantization, optical hardware or training-quality evidence.

## Reproduction

Source b28b54d2ae28a66f1e044d3c6c5794829cdb54c1; NumPy 2.4.0, existing CPU SDK venv, one BLAS/OMP thread. From repository root:

```
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -m unittest discover -s research/causal-kernel -p 'test_*.py' -q
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python research/causal-kernel/benchmark.py --output result.json
```

Nine combinations T=256,1024,4096; d=4,16,32; m=8; normalized random complex q,k; real Gaussian values, seed20261211; g(t)=(1+t/128)^-2; eps=1e-9; direct tile128, FFT feature block16. Warm-up/reference followed by three alternating samples. Full raw measurements in result.json. This is a bounded CPU pilot, not controlled hardware benchmarking. At T4096,d4 3.52x faster than this tiled NumPy reference, d16 4.18x slower, d32 12.57x slower. Max absolute error 1.017e-13, no guard activations on nine random cases. Five tests including exact rank, fallback under near cancellation and prefix agreement. At T4096,d32 two feature arrays 64 MiB plus explicit per-block arrays ~22.5 MiB (not peak RSS; excludes temporary feature construction, FFT internals, other arrays). Tiled direct has only 524288 pair cells at a time; no memory superiority claim over tiled kernels. Need compare time-contiguous FFT layouts, larger d/m and realistic inputs; optimize only if evidence justifies. No new dependencies, no GPU/NPU, no trained model evaluation.
