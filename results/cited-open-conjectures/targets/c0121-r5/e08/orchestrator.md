{
  "action": "deepen",
  "reason": "The exhaustive A5 baseline tests boundary edges at 1. Varying one boundary weight tests whether that specialization hides a failing slice. Any strict failure at a positive rational weight lifts to an ordinary coefficient-free A7 counterexample.",
  "hypothesis": {
    "idea": "Keep one octagon boundary edge s symbolic. For a fixed slice of a compatible product, write its q-th coefficient as F_q(s). Test whether F_q(s)^2−F_{q−1}(s)F_{q+1}(s) becomes negative for some s>0 despite being nonnegative at 1.",
    "why": "Glue a quadrilateral along s, with initial diagonal t and flip t'=(1+s)/t. The original factors are compatible with t'. For M(t')^D, fixing the t-exponent at −D and the s-exponent at K gives the exact row A_q=Σ_r [s^r]F_q(s)·binom(D,K−r). For s=a/b>0, take D=(a+b)m and K=am. Then A_q/binom(D,K) tends to F_q(a/b), so every strict tilted failure persists at finite m.",
    "compute": "Start with the recorded p05·p15^d·p25 extremal family, then scan mixed A5 products through degree 8 up to polygon symmetry, retaining the boundary exponent during Ptolemy expansion. Use exact univariate sign isolation rather than a weight grid; also test for a descent followed by an ascent at the same weight. For a hit, choose rational a/b in the failing interval, double m until the integer row fails, and independently reconstruct the A7 certificate in the ordered glued seed. Report the finite monomial and exact entries, not the limiting inequality."
  }
}
