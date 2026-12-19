{
  "action": "deepen",
  "reason": "The unequal-totient searches target monic factors with constant 1. Equal totients offer a different target: a monic irreducible factor F with constant 2 immediately certifies a counterexample, because the reciprocal sum must also contain the distinct irreducible factor x^deg(F)F(1/x). Neither factor is cyclotomic. Degree 4 is the first possible case and admits an all-index search.",
  "hypothesis": {
    "idea": "Search equal-totient sums for a monic quartic factor with constant 2, using the common totient cutoff D < 3000.",
    "why": "The reported zero-free disk and reciprocity bound every root modulus by R=100/71, ruling out a quadratic factor with constant 2. A quartic factor has two nonreal conjugate pairs whose radii multiply to sqrt(2), so every radius is at least sqrt(2)/R > 1, with inverse radius below 249/250. For distinct equal-totient indices the only prime-power ratio is odd n paired with 2n; there the sum divided by 2 is monic with constant 1, so F cannot divide it. Otherwise the resultant sieve gives |Res(F,Φ_n)|=1. Since M(F)=2, the Möbius product bound gives log|Res(F,Φ_n)| ≥ D log(2) − 4·2/(1−249/250), which is positive for D ≥ 3000.",
    "compute": "Enumerate all indices with φ(n)<3000 by inverse totients and group by φ(n). Enumerate F=x^4+a x^3+b x^2+c x+2 with |a|≤5, |b|≤11, |c|≤11 from the outer radius bound; retain irreducibles without real roots. Within each totient group find opposite Φ_n(257) residues modulo |F(257)|, then test every survivor by exact polynomial division. For a hit, report both indices, F, its reversal, and the exact quotient by their product. Otherwise report the candidate and survivor counts as an auditable all-index exclusion."
  }
}
