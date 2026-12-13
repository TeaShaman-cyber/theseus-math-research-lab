# Feynman-point pattern cluster — exploratory pilot v1

Coordination: [#239](https://github.com/TeaShaman-cyber/theseus-math-research-lab/issues/239).
Status: exploratory, not a preregistered test of the original discovery process, not a proof of normality or evidence of a hidden generator.

## Reproduction

From the repository root, use Python 3.12 and the existing hash-locked QA environment:

```sh
python3 -m unittest discover -s tests -p test_feynman_pattern.py
python3 tools/research/feynman_pattern.py --n 100000 --seed 239
```

The versioned [receipt](evidence/pilot-v1.json) records Python, NumPy, SymPy, seed, sample sizes, features and the SHA-256 of the 1530-digit prefix. SymPy evaluations at 1560 and 1600 significant digits agree on the prefix; a separate mpmath run also reproduced the claims in #239. The prefix includes the integer digit 3. The central 999999 is positions 763..768 in that string, or fractional positions 762..767.

## Exact histogram tail

The observed frequency vector c=(0,2,3,6,3,3,3,1,3,3) has point mass 27!/(10^27 product(c_i!)), approximately 1.62074e-7. The probability of a histogram at least as unlikely by the labeled multinomial mass is instead the sum over all count vectors with mass <= the observed mass. Enumerate sorted vectors with total 27 and length 10, weighting by 10!/product(m_j!) for their label permutations. The 2112 vectors account for exactly 10^27 strings. Result: 2983009114738994606509/6250000000000000000000 = 0.47728145835823915. No rare tail under this particular ordering. Exact profile mass is not a p-value. This ordering tests general multinomial rarity, not a separately preregistered digit-specific hypothesis.

## Pilot null and bounded search statistic

H0: IID uniform decimal digits, conditional on initial 3 and the central six 9s, not conditional on the center being the first run. For each 1530-digit string, split into three 510-digit sums; let increments be d1 and d2.

Fixed features (larger is more extreme):
- negative max(|d1-39|, |d2-39|, |d1-d2|)
- negative log of the labeled multinomial mass for the 27 fractional digits.

Adaptive features:
- maximize the same negative distance over all positive divisors of 999999 <= 4590 (includes 39).
- maximize negative log of the *unlabeled* histogram profile mass (labeled mass times number of label permutations) over fractional prefix lengths 18..36 inclusive. Round log masses to 12 decimal places to preserve numerical ties.

For each model separately, estimate inclusive marginal upper tails using 100,000 anchor-conditioned control strings, with add-one smoothing. Sum negative base-10 logarithms of the two tail estimates to form a score. On a disjoint second simulated sample of 100,000 strings, evaluate the same statistic using the same calibration set; count scores >= the observed score. This accounts for dependence between the two features under the specified null, without multiplying uncalibrated p-values. The two samples are consecutive nonoverlapping PRNG draws using PCG64 (NumPy default_rng, seed 239); they are not real independent physical sources.

Fixed: 44 exceedances, smoothed 45/100001 ~ 0.000450.
Adaptive: 470 exceedances, smoothed 471/100001 ~ 0.004710.
Ratio ~10.47. These are exploratory conditional tail estimates; simulation variability and the arbitrary grammar choices limit interpretation. The adaptive model changes both the statistic and the permitted choices; ratio is not a universal multiplicity correction.

## Boundaries and next experiments

- Neither grammar reconstructs the observer's actual search. Both were chosen after seeing the posts, with no confirmatory claim. The two-feature model omits palindromes, aligned triples, choice of anchor, base, window, segmentation, magic geometry and Collatz. It cannot provide a global p-value.
- The exact histogram tail and pilot do not contradict the earlier exact point mass.
- The earlier arithmetic identities and diagram claims are documented in #239; full lower-right geometry remains unaudited.
- Next freeze a more complete finite rule grammar with costs, ideally with the observer's input; compare matched anchor selection and held-out control windows/other constants. Add independent review before scientific correspondence/publication. No claim of collaboration before agreement.
