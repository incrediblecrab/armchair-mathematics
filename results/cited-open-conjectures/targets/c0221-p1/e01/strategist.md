[
  {
    "idea": "Test whether unequal column residues destroy the top classical harmonic in G(4,1,4), with one row and exponent residues r=(0,1,2,3) modulo 4.",
    "why": "In divided powers, writing each exponent as r_j+4b_j makes the classical equations independent of r. The compressed degree-6 kernel is the one-dimensional S4 alternant line. The deformation distinguishes all four columns, so permutation symmetry no longer protects that line.",
    "compute": "Use basis indices b with sum B=5 or 6, corresponding to actual degrees 26 and 30. Stack the operators of orders 4k for k=1,2: column b contributes 1+q(r_j+4(b_j-k)) to row (k,b-k e_j) whenever b_j>=k. The classical comparison uses k=1,2,3,4 and is exactly the ordinary S4 divided-power system. Its nullities are 3 and 1 on 56 and 84 columns, respectively.",
    "progress_signal": "A 54-by-54 minor for B=5 or an 84-by-84 minor for B=6 nonzero at q=1 modulo 101 certifies a loss for formal q. Save the row and column indices and determinant residue. The residue block is a character space of the diagonal subgroup, so its loss alone disproves graded module isomorphism."
  },
  {
    "idea": "Test whether two boundary coefficients in a last-column expansion become incompatible in G(2,1,4), with two rows, all four column totals odd, and bidegree (5,5) or (6,6).",
    "why": "Here all column residues are identical. The possible obstruction instead comes from mixed derivatives: the last-column coefficient indexed by (2,1) can be reconstructed from either (1,0) or (0,1). Higher coefficients must satisfy both these path agreements and the independent order-4 equations.",
    "compute": "Expand the last column in divided powers with coefficients f_b on the first three columns. Equation (1.4) gives D^(3)_{q,a} f_b=-(1+q|b|)f_{b+a}. Use one order-2 path to reconstruct every odd-total coefficient from f_(1,0) and f_(0,1), retaining all other paths as equations rather than assuming agreement. Impose all feasible orders 2,4,6,8 on the reconstructed coefficients; this stack works both formally and at zero. Restrict the three remaining column totals to be odd.",
    "progress_signal": "Compare the reduced constraint rank over Q at zero with its rank at one. A strictly larger rank at one, certified by a minor together with the exact classical rank, proves fewer formal solutions: every eliminated denominator is a product of 1+q|b| and is nonzero at both evaluations. If ranks tie, compute the reduced rank over Q(q)."
  },
  {
    "idea": "Look for a classical S5 alternant that cannot lift even to first order in q, in multilinear multidegree (1,...,1) on six or seven rows.",
    "why": "This tests the first symmetric group beyond the paper's all-row verification. In the multilinear sign component, a monomial records a partition of the row labels into occupied columns. Classical deletion gives every eligible block weight one; deformation weights it by its surviving size, potentially breaking a signed cancellation.",
    "compute": "Use signed column-orbit sums indexed by set partitions into four or five blocks; fewer blocks give zero by swapping empty columns. This leaves only 80 source columns for six rows and 490 for seven. Stack deletions of nonempty row subsets S of size at most five. A deletion contributes only if S lies in one block B, with coefficient 1+q(|B|-|S|) and the sign of relabeling the surviving blocks canonically. Write the resulting matrix as M0+qM1.",
    "progress_signal": "Find rational vectors v,u with M0 v=0, uᵀM0=0, and uᵀM1 v nonzero. These vectors are an exact certificate: the first-order lift equation M0 v1=-M1 v is inconsistent, whereas unchanged formal rank would let every classical kernel vector lift. If all pairings vanish, that rules out only first-order loss; check formal rank for higher-order loss."
  }
]
