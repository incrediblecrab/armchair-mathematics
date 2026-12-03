{
  "action": "extremes",
  "reason": "The five-column census tested excess degrees K=4,5. At the top one-row degree K=10, every ordered residue block has classical nullity exactly one. A single full-rank minor can therefore settle a candidate without computing any classical rank.",
  "hypothesis": {
    "idea": "Test whether the unique top-degree classical harmonic fails to lift when all five residues differ. Start with ℓ=1, G(11,5), residues r=(0,1,3,6,10), and total degree 130.",
    "why": "In divided powers, write each exponent as r_j+11k_j. At q=0 the block is dual to degree 10 of the S₅ coinvariant algebra, whose Hilbert series has top coefficient one. Its kernel vector is explicitly the signed indicator of permutations of (0,1,2,3,4).",
    "compute": "Index the 1001 columns by weak compositions k of 10 into five parts. For s=1,2 and |a|=10−s, put 1+q(r_j+11a_j) in column a+s e_j of row (s,a), and zero elsewhere. Test this 1210×1001 matrix at q=1 modulo 65537. If full rank, retain the pivot rows, basis order, and nonzero determinant residue: this proves formal nullity zero. If deficient, screen other residue profiles cheaply: taking m=65538 realizes arbitrary modular coefficients a_j+c_j at q=1 by choosing r_j=(c_j−1) mod 65537. Do not count deficient samples as lifts; for the initial profile, use all orders s=1,…,10 and an exact rational-function lift to certify equality."
  }
}
