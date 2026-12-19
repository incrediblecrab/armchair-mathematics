[
  {
    "idea": "Look for a parity dip around a triangle, rather than across a separator. In the nonagon take the ordered seed (a,u), where a=(p03,p36,p06), u=(p02,p35,p68), and use M=p14^m p47^m p17^(m+h), with 2≤m≤16 and h∈{0,1,3}.",
    "why": "The three compatible factors cross different pairs of sides of the central triangle. Their paired ear increments (1,1,0), (0,1,1), (1,0,1) generate an index-two lattice. Single-ear increments can fill the other parity class; the question is whether they fill it with enough multiplicity.",
    "compute": "Write m_i=(m,m,m+h)_i with cyclic indices, s_i=m_i+m_{i−1}, and g_e=[z^e]∏(1+z_{i+1}+z_i z_{i+1})^{m_i}. Ptolemy gives [a^(k−s)u^(e−s)]M = g_e ∏_i binom(s_i−e_i, k_i−m_i−e_{i−1}+e_{i+1}), with out-of-range choices zero. Tabulate the three-dimensional array g first. Along an ear direction each binomial multiplier is log-concave with interval support, so only dips or holes already present in g need a full-coefficient check.",
    "progress_signal": "A dip in g isolates a candidate, not a counterexample. Keep the same k at all three ear exponents and report the translated Laurent exponents and exact coefficients only if the dip survives."
  },
  {
    "idea": "Use half-turn symmetry to separate even and odd contributions. In the decagon let ρ add 5 modulo 10, take seed (05,02,24,04,57,79,59), and set M=Fρ(F), F=p17^r p18^s, with r,s≥1 and r+s≤5. The rotated factors are p26 and p36; all four diagonals are compatible.",
    "why": "On a p05-slice whose other exponents agree in half-turn pairs, swapping the two chosen F-exponents preserves the slice. Equal exponent pairs contribute only at even p05-powers. Two such contributions two powers apart identify a specific odd coefficient to test for a deficit.",
    "compute": "Expand only F by Ptolemy. For each exponent v, hash it by the six off-05 entries of v+ρ(v). Select keys containing entries with consecutive v05 values. For each selected key α compute the three full coefficients by summing c_v c_w over all ordered pairs with off-05 part of v+ρ(w) equal to α and v05+w05 equal to the requested power.",
    "progress_signal": "At q=2t+1 compare a_q² with a_(2t)a_(2t+2) exactly. This distinguishes a genuine symmetry-induced deficit from a parity pattern in only the equal-pair contributions."
  },
  {
    "idea": "Test arbitrarily large powers near a Newton-polytope vertex without expanding those powers. Start with the alternating A8 path 1→2←3→4←5→6←7→8. Mutate in order (1,3,5,7,2,4,6,8) twice; in the resulting cluster y take P=y3 y4 y5 y6 and M=P^m.",
    "why": "At a fixed displacement δ from a vertex of P^m, the coefficient is a polynomial in m. If the two neighboring displacements together admit more nonconstant factor choices than twice the middle one, the log-concavity difference can have negative leading coefficient. This tests eventual failure, not whether a numerical ratio approaches one.",
    "compute": "Screen small integer weights w for a unique minimizing exponent v of P with coefficient 1. Write x^(−v)P=1+G. For offsets of w-height at most 5 compute A_δ(m)=Σ_{k=0}^5 binom(m,k)[x^δ]G^k by sparse multiplication; this is exact because every term of G has positive integer height. Test D(m)=A_δ(m)²−A_(δ−e_j)(m)A_(δ+e_j)(m) only when all three offsets are within the height window.",
    "progress_signal": "A negative leading coefficient guarantees an explicit witness can be found by doubling integer m until D(m)<0. Report that m, the central Laurent exponent mv+δ, the direction j, and the three integer coefficients."
  }
]
