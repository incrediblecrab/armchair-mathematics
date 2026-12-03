[
  {
    "idea": "Reduce P to a dimension-free noise bound: NS_{1/m}(f) ≤ Kd/√m for every positive integer m, where NS is the probability of a sign change under independent bit flips.",
    "why": "Choose independent uniform bucket labels h(i) in Fin m and signs aᵢ. Set g(y) = f((aᵢ y_{h(i)})ᵢ). Flipping bucket j flips each original coordinate independently with probability 1/m; the random signs make the starting vertex uniform independently of the buckets. Thus E[I(g)] = m NS_{1/m}(f).",
    "compute": "Prove the identity by finite sums in Lean. Substituting signed bucket variables into p and reducing exponents modulo two preserves cube evaluations and gives degree at most min(d,m). For the converse use m = 2n: conditional on flipping coordinate i, the probability of flipping no other coordinate is at least 1/2 by the union bound.",
    "progress_signal": "A verified equivalence: P implies the noise bound with K = C, and NS_{1/(2n)}(f) ≥ I(f)/(4n) gives the reverse implication with C = 2√2 K."
  },
  {
    "idea": "Bound the signed sum of edge orientations above a threshold, rather than its second moment.",
    "why": "Write zᵢ = cubeCoord x i, let Dᵢp be half the difference of the two endpoint values, and set G = Σᵢ zᵢ sgn(Dᵢp). Pairing endpoints gives I(sgn(p−t)) = E[sgn(p−t)G] = 2 E[1_{p≥t}G], including ties. Only these threshold sums need bounding.",
    "compute": "First formalize the pairing and recover I ≤ √n for affine p, where E[G²] = n. Then expand E[G²]: for i ≠ j the cross term is at most the probability that flipping j changes sgn(Dᵢp). This gives A(n,d)² ≤ n(1+A(n−1,d−1)) for maximal influence A.",
    "progress_signal": "The recurrence yields an unrestricted O(n^{3/4}) quadratic bound and identifies exactly where it loses. For the multilinear representative of p = (Σᵢ zᵢ)²−1 with even n, G = −n throughout the middle layer, so its root mean square really is Ω(n^{3/4}); a sharper proof must avoid that uniform second-moment estimate."
  },
  {
    "idea": "Search for a counterexample among quadratics symmetric within blocks, using exact weighted edge counts rather than sampled influence.",
    "why": "For k blocks of size m, a quadratic q in the block Hamming weights r lifts to a cube polynomial of degree at most two after multilinearization. The grid edge r → r+eⱼ contributes exactly 2(m−rⱼ)∏ₗ binom(m,rₗ)/2^{km} to influence if its labels differ.",
    "compute": "Start with m = 2 and k = 2,3. Enumerate linear and quadratic coefficients in {−1,0,1}; for each polynomial sweep thresholds in sorted value order, moving tied vertices together. Retain the coefficients, threshold, and integer cut count for each best ratio I/(2√(km)).",
    "progress_signal": "Each candidate has a directly checkable certificate. To pursue not-P, extract a pattern with growing k: on every block fiber a degree-d threshold has at most d sign transitions, each contributing O(√m), so fixed k cannot give an unbounded ratio. Beating the symmetric benchmark at one size is not a disproof."
  }
]
