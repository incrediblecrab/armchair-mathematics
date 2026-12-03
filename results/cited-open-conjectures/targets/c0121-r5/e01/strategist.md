[
  {
    "idea": "Test whether one flip from a fan destroys log-concavity in a layer that requires exact binomial division.",
    "why": "In the heptagon fan (u,z,v,w)=(p02,p03,p04,p05), flipping z gives y=p24 with zy=u+v. If f_m is the coefficient of z^m in M, then for m<0 the coefficient of y^(-m) is f_m/(u+v)^(-m). The fan theorem controls the original coefficients, not those of this quotient.",
    "compute": "Enumerate products of at most three distinct noncrossing heptagon diagonals of total degree at most 6. Compute f_m by Lemma 5.1, perform the exact division before taking slices, and scan the u and v directions of each quotient. Include missing exponents as zeros.",
    "progress_signal": "A triple L,C,R at consecutive exponents with C²<LR certifies failure. Record M, m, the direction and fixed exponents, and the quotient coefficients. For this or either later search, the comparison seed is immediate: complete the factors of the same M to a triangulation. There its entire expansion is one monomial with coefficient 1."
  },
  {
    "idea": "Test compatible factors whose crossed-diagonal intervals overlap without being nested, even in an acyclic seed.",
    "why": "In the nonagon zigzag seed T=(p18,p28,p27,p37,p36,p46), the compatible diagonals p04 and p58 cross positions [1,5] and [3,6], respectively. Thus both factors use positions 3,4,5, but each also has a private end. The fan's laminar coefficient formula does not control how a fixed Laurent exponent is split between these factors.",
    "compute": "Use Ptolemy with boundary edges 1 to expand M=p04^a p58^b p05^c, where a,b≥1, c is 0 or 1, and a+b+c≤6. The optional p05 is compatible with both and crosses all six seed diagonals. Cache the three expansions and their sparse integer powers. Scan all six directions, retaining the two single-factor powers as controls.",
    "progress_signal": "Look specifically for failure with three positive consecutive coefficients: rank slices by the exact ratio LR/C². A ratio above 1 certifies failure without any support gap. If none exceeds 1, report the maximum and tested exponent range rather than treating a near equality as a counterexample."
  },
  {
    "idea": "Test for a valley where contributions combine along a degree-zero diagonal shared by two internal triangles.",
    "why": "Use the decagon seed T=(p02,p24,p25,p05,p58,p57,p08). Its internal triangles (0,2,5) and (0,5,8) share p05. The grading deg(pij)=((−1)^i+(−1)^j)/2 makes Ptolemy homogeneous and gives T degrees (1,1,0,0,0,−1,1). Only p25, p05 and p58 can have nonsingleton slices; p19 and p36 both cross the shared p05.",
    "compute": "Expand p19^a p36^b D^c by exact Ptolemy multiplication for D=p16 or p39 separately, a,b≥1, 0≤c≤2 and a+b+c≤6. As a calibration, for p19²p36 the p05 slice with the other exponents (−1,−1,1,0,−1,−1) in T order is (2,4,2) at q=−2,−1,0. Scan the three degree-zero directions after varying the multiplicities.",
    "progress_signal": "Record any i<j<k on one fixed slice with a_j<min(a_i,a_k). Those three indexed coefficients disprove unimodality even if the valley is a plateau or contains several zeros. Claim failure of log-concavity only if a consecutive triple separately violates its inequality."
  }
]
