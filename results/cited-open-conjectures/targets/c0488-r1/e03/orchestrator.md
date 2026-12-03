{
  "action": "deepen",
  "reason": "The (3,4,9) target can be tested on a smooth curve without guessing whether a proposed residual set lies in a reduced complete intersection. The grid calculation is already sharp; the open question is geometric.",
  "hypothesis": {
    "idea": "Look for a basepoint-free divisor A of degree at most 35 on a smooth (3,3,3) curve C in P^4 with h^0(A)≥6 and a reduced divisor Z in |3H−A|, where H is the hyperplane class.",
    "why": "Then |Z|=81−deg(A)≥46, versus H′_6(3,4)=45. Multiply six independent sections generating A by the section cutting out Z. The resulting sections lift to cubics because C is a complete intersection. Those six lifts and the three defining cubics are independent and have common zero set exactly Z.",
    "compute": "Over characteristic zero, start with B⊂P^3 defined by Σx_i³=Σi·x_i³=0 (i=0,…,3) and the triple cover π:C→B given by w³=x_0x_1x_2. The 27 branch points Q_i are simple; write P_i for their ramification points. Test A=π*D+Σe_iP_i, e_i∈{0,1,2}. Compute h^0(A) exactly as Σ_{j=0}² h^0(B,D−jH_B+Σ⌊(e_i+j)/3⌋Q_i) using the three eigenspaces. For any survivor, verify generation and exhibit a reduced member of |3H−A| before claiming a counterexample."
  }
}
