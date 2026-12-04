{
  "action": "synth",
  "direction": "notP",
  "reason": "Neither direction is settled. Combine the bounded function `pickZetaB` with Harnack’s inequality to seek a counterexample certified by one strict inequality at a rational point. Unlike the boundary-gap test, this requires no contour estimates.",
  "hypothesis": {
    "idea": "First prove that B = pickZetaB is holomorphic and |B| < 1 on Re(s) > 1/2, closing the floor-integral representation and the removable singularity at 1. Under P, `pickZetaB_zero_free_iff` then makes −log|B| positive harmonic. Compare s = σ+iT to p = 2+iT. The half-plane Harnack factor is 3/(2σ−1), independent of T.",
    "why": "The reciprocal Euler series gives |ζ(p)| ≥ 1/ζ(2) > 1/2. Since |p−1| ≥ |p|/2, this gives |B(p)| ≥ 1/(16|p|). Thus P implies |B(σ+iT)| ≥ (16√(4+T²))^(−3/(2σ−1)) throughout 1/2 < σ < 1. Conversely, at any right-strip zero the left side vanishes and the right side is positive, so by continuity the inequality fails even at a nearby point with rational coordinates.",
    "compute": "For σ=a/b in lowest terms with b>0 and rational T, certify a rational upper bound U for |B(a/b+iT)|². The final check is exact: U^(2a−b) · [256(4+T²)]^(3b) < 1. Formalize this implication before searching points with unusually small |B|; a passing certificate proves `answer_notP`, while an unsuccessful search does not prove P."
  }
}
