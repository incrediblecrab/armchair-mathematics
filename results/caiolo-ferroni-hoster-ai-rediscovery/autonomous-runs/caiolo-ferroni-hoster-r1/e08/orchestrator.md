{
  "action": "deepen",
  "reason": "Test five-block matroids in which contracting the fifth block changes which Ingleton inequality is violated. The four-block exclusions cover the deletion and contraction separately, but not the flags passing through partial subsets of the fifth block.",
  "hypothesis": {
    "idea": "For a pair e in [4], let V_e have empty-set rank 0, singleton ranks 2, pair ranks 3 except V_e(e)=4, and all larger ranks 4. Choose distinct pairs e,d, an integer p≥1, and m(J)=Σ_{i∈J}u_i with nonnegative integer u_i. Set f(J)=pV_e(J)+p|J|+m(J), g(J)=pV_d(J)+m(J), and c=4p. Define the five-block profile by F(J)=f(J) and F(J∪{5})=c+g(J) for J⊆[4]. Test both intersecting and disjoint e,d.",
    "why": "This gives valid matroids: f and g are polymatroid ranks, and f−g is nondecreasing along every cover, from 0 to c. After contracting k independent elements of block 5 and deleting the rest of that block, the rank on a union J of full remaining blocks is min(f(J),c−k+g(J)). Thus k=0 and k=c violate Ingleton in different orientations, and intermediate contractions switch between the two profiles at different thresholds for different J.",
    "compute": "Start with p=1, e=34, d∈{13,12}, and Σu_i=1 (rank 9); then vary the u_i up to rank 18 and include p=2. For block sizes n_i≥F({i}), use occupancy rank min_{J⊆[5]}(F(J)+Σ_{i∉J}s_i) and the exact flat-extension recurrence. Vary n_5 independently of the other sizes to change the weight of partial-contraction flags. Prioritize failed separators for exact Sturm counts; report failure only with explicit parameters, H*, and a certified deficit of nonpositive real zeros counting multiplicity."
  }
}
