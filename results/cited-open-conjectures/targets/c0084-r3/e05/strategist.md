[
  {
    "idea": "Glue two known defect jumps across a shared parabolic. Take J={a,b}, with m_ab=2, m_ac=m_bd=3, m_bc=m_ad=4, and m_cd=∞. The factors F_i=⟨a,b,i⟩ for i=c,d are both B₃.",
    "why": "Each factor supplies a control: at top i·w₀(F_i), the degrees at ab and iab are 8 and 9 respectively, by Table 1 and Lemma 6.1. The two factors interchange the roles of a and b. A mixed interval could retain a positive witness while its positive reflection images lose different required descents.",
    "compute": "Set p_i=i·w₀(F_i)·ab and let m_J take the maximal right-coset lift. Test the 16 tops w=m_J(p_c h p_d v), with h∈{e,a,b,ab} and v∈{e,c,ac,bc}. All have length at most 18. Build each full ideal by subwords. At every vertex, delete each letter of one reduced word and reduce the result: this enumerates all downward reflection edges, including long ones. Reverse the edges to obtain degrees and propagate positive witnesses down covers.",
    "progress_signal": "First recover the two control degrees. For mixed tops, record zero-defect maximal bottoms with positivity above and which of a,b each positive upward image loses. If none retains both, output x,w, a positive z, and the degree of every literal maximal upward neighbor."
  },
  {
    "idea": "Search even signed permutations in D₅ and D₆ for a defect that cannot be detected by a single-coordinate sign change.",
    "why": "A sign flip can rescue detection in B but is not a reflection in D. At the D fork, an ordinary swap and a swap negating both entries can also lose different descents. This suggests an obstruction without assuming that either Bruhat order or defect transfers from B.",
    "compute": "Let r swap and negate entries 1,2, let s_i swap entries i,i+1, and take J={r}∪{s_i : i odd, 1≤i<n}. There are only 240 and 1,440 maximal representatives respectively. Precompute their type-D Bruhat comparisons by subwords. At each maximal u≤w, count all n(n−1) swap and negated-swap reflections whose image has maximal lift ≤w. Use the resulting degrees to find positive witnesses above zero bottoms; test neighbor maximality on the literal image, not its lift.",
    "progress_signal": "Tabulate the missing fork descents of positive upward images. Also test C=D_R(x)∩D_R(w): if no positive image retains C, then (x,w,C) qualifies even if a detector retained the smaller J. Save the witness and complete literal C-neighbor degree list."
  },
  {
    "idea": "Make three independent Grassmannian bounds compete in affine A₅. In period six take J={s₁,s₃,s₅}, so maximal windows have three descending pairs.",
    "why": "For K_i=S∖{s_i} and i=0,2,4, the ideal of a maximal top w is the intersection of the three ideals with tops m_{K_i}(w). Monotonicity for each individual bound does not compare the sizes of their neighbor-set intersections. The earlier affine-A windows had at most two cuts.",
    "compute": "Use windows [a₁+6,b₁,a₂,b₂−6,a₃+6,b₃−6], with the a's permuting {1,3,5} and the b's permuting {2,4,6}, then exchange the parity sets. Require b₁<a₂ so all three omitted generators are ascents. For these at most 72 tops, enumerate vertices of corank ≤7 by downward covers. Reverse all single-letter deletions within that region to count upward edges exactly: q_w(u)=#up−corank, since no upward neighbor can leave the region.",
    "progress_signal": "Among zero bottoms with a positive witness, look for each cut rejecting a reflection image admitted by the other two; test this against the three lifted tops by affine rank counts. The decisive count is still the number of positive literal neighbors retaining all three descending pairs: zero, with the window triple x,z,w and full neighbor degrees, certifies failure."
  }
]
