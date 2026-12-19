[
  {
    "idea": "Ternary slices with incompatible sums: take (q,r,k)=(3,5,5), so a length-25 sequence must avoid a 15-term zero sum. In F9² × F3, use the two slices (x,x²,0) and (x,x²,1), also testing (x²,x,1) as the upper slice. Choose 13 of the 18 points; double 12 and leave one single.",
    "why": "The last coordinate forces the number of upper-slice terms to be a multiple of 3. Each slice already excludes three-term zero sums: on the parabola, x+y+z=0 and x²+y²+z²=0 force x=y=z, and no point occurs three times. The question is whether the two slices can also obstruct all six splits of 15.",
    "compute": "Use F9=F3[t]/(t²+1). Precompute the attainable j-term sums in F9² for each slice multiplicity pattern by indexed subset DP. There are only 111384 support-and-singleton choices per orientation. For each, intersect the lower (15−j)-sumset with the negated upper j-sumset for j=0,3,6,9,12,15, including the empty subsequence at j=0.",
    "progress_signal": "Record the minimum number of nonempty intersections. Zero gives an explicit sequence and six disjointness checks certifying N_15=0; a positive minimum excludes both orientations if both are exhausted."
  },
  {
    "idea": "Dyadic lift obstruction: take (q,r,k)=(4,5,5). Choose 12 distinct residues a_i in F2⁵ with total XOR zero. Lift each to g_i=a_i+2b_i in C4⁵, using eleven lifts three times and the twelfth twice. This gives length 35 against target 20.",
    "why": "The quotient template eliminates every target using only pairs, independently of the lifts: ten selected pairs omit two distinct residues, so their divided sum is nonzero. The upper bits b_i can now be chosen specifically to obstruct selections with odd multiplicities.",
    "compute": "Normalize an affine frame to 0,e_1,…,e_5; choose five more residues and force the last by XOR. For each distinguished double and parity mask v with XOR_i(v_i a_i)=0, write selected counts as u_i=v_i+2h_i. A subset DP over the eligible h_i in {0,1} collects the forbidden carries F_v={(Σu_i a_i)/2 mod 2 : Σu_i=20, u_i≤m_i}, using 0/1 integer representatives for a_i. Reject a full F_v immediately; otherwise solve the constraints XOR_i(v_i b_i) not in F_v. Affine shear and translation allow the six frame upper bits to be fixed to zero.",
    "progress_signal": "A satisfying assignment specifies every term. Independently count indexed subsequences over C4⁵ and require N_20=0. An unsatisfiable carry system excludes that quotient template and double placement, not the parameter triple."
  },
  {
    "idea": "A gap between whole 9-blocks and mixed selections: take (q,r,k)=(9,4,4), length 68 and target 36. Use seven distinct support points 0,e_1,…,e_4,u,v, with u,v in {0,1,−1,3}⁴. Give them multiplicities m_i=9h_i+8−d_i, where h_i,d_i are nonnegative, Σh_i=2 and Σd_i=6.",
    "why": "There are exactly two whole 9-blocks, and seven support points is the minimum that can hold the remaining 50 terms without a third. Thus a 36-term zero sum needs a mixed residue relation. Including coordinates equal to 3 tests relations that vanish on reduction modulo 3 but need not vanish modulo 9.",
    "compute": "Identify support pairs under coordinate permutations and interchange of u,v. For each support, enumerate just 81 residue profiles: choose the selected counts at u,v modulo 9, solve for the four basis counts by coordinate balance, then solve for the zero count by length modulo 9. Use representatives ρ_i in 0,…,8. Before distributing h, discard any deficit vector admitting ρ_i≤8−d_i with Σρ_i in {18,27,36}: whole blocks already complete that selection to 36.",
    "progress_signal": "For each survivor and each of the 28 block allocations, retain profiles with ρ_i≤m_i. Such a profile attains exactly the multiples of 9 from Σρ_i through Σρ_i+9Σfloor((m_i−ρ_i)/9). Explicit multiplicities and an 81-profile table in which no interval contains 36 certify N_36=0 exactly."
  }
]
