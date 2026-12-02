{
  "action": "deepen",
  "reason": "Pivot from binary fibers to transversal matroids with crossing rank constraints. This tests a different source of root collisions, and block symmetry makes large disparities in block size cheap to explore.",
  "hypothesis": {
    "idea": "Arrange four slot blocks of capacities c_i on a cycle. Each of the m_i elements of class i can match any slot in blocks i or i+1, with indices modulo four. Independent sets are the matchable sets. Start with c=(1,2,3,4) and (1,2,4,5), giving ranks 10 and 12 when m_i>=c_i.",
    "why": "Adjacent pairs of element classes compete for slots under overlapping, nonnested Hall constraints. Making adjacent classes large versus opposite classes large changes which constraints dominate. Once m_i exceeds c_i+c_{i+1}, further growth changes flat multiplicities without adding flat types.",
    "compute": "For a vector a of selected counts, the minimum vertex-cover formula gives R(a)=min_U(sum_{j in U} c_j + sum_{i: {i,i+1} not contained in U} a_i), over the 16 slot-block subsets U. Keep a as a flat exactly when R(a+e_i)>R(a) for every i with a_i<m_i. A fixed flat a has product_i binom(m_i-a_i,b_i-a_i) superflats of type b>=a. Use these counts in K H*=V. Vary each m_i among c_i, c_i+c_{i+1}, and c_i+c_{i+1}+N for N=1,8,64,512, allowing unequal scales. Use exact Sturm counts on square-free Gamma; independently recompute any failure by complementary flag counts and report the capacities, multiplicities, polynomial, and root-count certificate."
  }
}
