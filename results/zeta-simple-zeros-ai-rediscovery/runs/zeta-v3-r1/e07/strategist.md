[
  {
    "idea": "Use the positive index of a contour moment matrix to detect simple critical-line zeros. Set F(z) = ξ(1/2+iz) and integrate p(z)² F′(z)³/F(z) around a conjugation-symmetric rectangle with zero-free boundary, dividing by 2πi. This defines a real quadratic form Q on real polynomials p.",
    "why": "A multiple zero contributes no residue. A simple real zero r contributes (p(r)F′(r))², while a nonreal conjugate pair contributes 2(Re(w)²−Im(w)²), where w = p(r)F′(r). Thus each pair supplies at most one positive direction, despite costing two zeros.",
    "compute": "Formalize the finite residue-list inequality first. On a d-dimensional subspace where Q is positive definite, evaluation at the S simple real roots together with Re(w) at the C simple pairs is injective: its kernel has Q ≤ 0. Hence d ≤ S+C and 2d−N ≤ S. Test sharpness on F = (X−1)(X−2)(X−3)(X²+1).",
    "progress_signal": "The test polynomial should give inertia (4,1) in degrees below five, certifying all three real roots as simple. For ζ the remaining target is explicit: certify d ≥ (1/2+δ)N uniformly to obtain κ = 2δ."
  },
  {
    "idea": "Count ordinary heights from which a Newton step is guaranteed to reach a simple zero of the real Hardy function F. Use h = 1/log T and centers t in [T/2+h,T−h]; no partition at unknown zeros is needed.",
    "why": "The two tests 2|F(t)| ≤ h|F′(t)| and 4h∫_[t−h,t+h] |F″(v)|² dv < |F′(t)|² guarantee a simple root within h. Cauchy–Schwarz keeps F′ within |F′(t)|/2 of its center value, so the endpoint values bracket zero and the derivative cannot vanish there or anywhere between them.",
    "compute": "Prove the two-test lemma for any real C² function, then cover the set G of passing centers by radius-h intervals about simple roots. Check that the tests pass on an open neighborhood of each zero of F(t) = sin(t/(2h)) before attempting estimates for Hardy Z.",
    "progress_signal": "The covering lemma gives |G| ≤ 2h S(T) after identifying simple Hardy roots with simple ζ zeros. Thus an ordinary-height estimate |G| ≥ pT and an upper bound N(T) ≤ C T log T would yield κ = p/(2C). The positive-measure estimate for ζ is the unproved input."
  },
  {
    "idea": "Replace the sharp height cutoff by two Laplace weights, with an explicit loss on returning to the original statement. Write L_S(s) and L_N(s) for sums of exp(−sγ) over the numerator and denominator zeros respectively, retaining denominator multiplicities.",
    "why": "For s = log(32)/T and x = exp(−sγ), the polynomial 32x²−x is at most 31 below the cutoff and nonpositive above it. Consequently 31 S(T) ≥ 32 L_S(2s)−L_N(s). The negative tail is controlled by the denominator alone; no estimate in short height intervals is needed.",
    "compute": "Prove the inequality for finite marked lists by splitting at γ = T, then pass to summable lists by truncation. Separately prove the transfer lemma assuming N(T) ∼ A T log T with A > 0: partial summation gives L_N(a/T)/N(T) → 1/a for fixed a > 0.",
    "progress_signal": "A smoothed liminf L_S(s)/L_N(s) ≥ 1/10 as s decreases to zero would then imply a sharp-cutoff κ of 3/(155 log(32)) > 1/200. The finite minorant and transfer are independently checkable; neither assumes that the smoothed saving has been proved for ζ."
  }
]
