[
  {
    "idea": "Test (k,q)=(22,9), target length 26, for a local factorization obstruction over the smallest admissible field of characteristic three.",
    "why": "The length-26 witnesses in the log do not descend to F9. Here the discriminant in the complete odd-length test is (s^13+1)/s, whose numerator factors over F9 as one linear and four cubic factors. This makes an exhaustive local-root sieve practical without prescribing a divisor or searching for a rational family.",
    "compute": "Set n=13 and r=6. Normalize c=1: scaling odd and even increments by a and b multiplies c by (ab)^13, and 13 is coprime to 8. Diagonal conjugation then makes the degree-six divisor B monic. Enumerate all 9^6 monic B, skipping B(0)=0. For every prime power dividing B, solve d²−s^6 d−1/s=0 modulo that power, retaining all singular lifts. Combine roots by CRT; each gives a unique d of degree below six. Form E=[1+s(s^6−d)d]/B, apply the full peeling test, and replay survivors using (1).",
    "progress_signal": "Report counts of admissible divisors, CRT roots, and successful peels separately. Zero successful peels after this exhaustive sieve certifies girth greater than 26; one replayed word establishes equality."
  },
  {
    "idea": "Test (k,q)=(54,4), target length 58, for failure of a weighted 29-cycle to support a single nilpotent Jordan block.",
    "why": "This avoids the reflected-word restriction. For odd n, expanding the complete half equation as continuants gives the path matchings plus one nonzero closing-edge weight, so P_e=x^n is necessary as well as sufficient. Over F4 every 29-cycle weighting can be written e_i=1/(d_i d_{i+1}): the closing equation has a unique nonzero square root. If H is the ordinary cycle adjacency matrix and D=diag(d_i), then det(xI−D⁻¹H)=P_e; the two oriented full-cycle terms cancel in characteristic two.",
    "compute": "Encode a Jordan chain rather than matching sums. Set y_0 to the all-ones vector and impose H y_{j+1}=D y_j for j=0,…,27 with every d_i nonzero. Since ker H is exactly the constants, these equations are equivalent to nilpotence: they demand a chain of length 29. Normalize d_0=1 by common scaling. Use two-bit F4 variables and one shared three-way multiplier selector per site across all layers. Run proof-producing SAT in 300-second slices; any satisfying assignment gives the weights directly.",
    "progress_signal": "A model yields a 58-move word to replay under (1). A checked UNSAT proof for the unrestricted encoding certifies a counterexample. A timeout or an UNSAT result with extra colors pinned does not."
  },
  {
    "idea": "Test (k,q)=(26,7), target length 30, for an obstruction to inflating a triangle into a 15-cycle by five-edge substitutions.",
    "why": "There is a specific arithmetic obstacle: a common symmetric interior (b,c,b) would require (c/b)²+3(c/b)+1=0, whose discriminant 5 is nonsquare in F7. The question is whether asymmetric interiors bypass that obstacle, as the existing evidence for equality would suggest.",
    "compute": "Write cell i as five nonzero weights (a_i,b_i,c_i,d_i,f_i). Group interior triples by their common path polynomial Q=x⁴−(b_i+c_i+d_i)x²+b_i d_i. For triples of cells in one group, enumerate all boundary pairs solving xQ−a_i[x³−(c_i+d_i)x]−f_{i−1}[x³−(b_{i−1}+c_{i−1})x]=x⁵, with cyclic indices. Eliminating the interiors gives P_e=x^15−x⁵Σ_i a_i b_i c_i d_i f_i, so test that single sum and replay any hit. If there is none, switch to the unrestricted degree-seven split from the log: only 3·7^7 pairs (c,d) are needed before factoring, since the nonzero 15th powers have index three in F7.",
    "progress_signal": "A zero sum gives an explicit equality witness, verifiable independently of the substitution identity. Failure of every cell triple rules out only five-edge substitution; only zero survivors of the unrestricted split and peel certify girth greater than 30."
  }
]
