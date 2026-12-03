{
  "action": "deepen",
  "reason": "A binary pair has matching predicted invariants. Both parameter tuples are reduced and have weighted sum 17, so both codes have length 65536. If the predicted rank 51 and kernel dimension 8 are verified, Corollary 7.8 gives inequivalence.",
  "hypothesis": {
    "idea": "Verify H_2^{3,4,0} and H_2^{2,1,2,2} as a counterexample with (r,k)=(51,8).",
    "why": "A column-rank calculation grouped by the number of nonconstant generator coefficients involved predicts contributions 3+18+26+4 for the first code and 4+21+22+4 for the second (empty support, singletons, pairs, triples). Both sums are 51. The predicted binary reduced-code kernel dimension is 1+sum(t_i)=8 for each.",
    "compute": "Certify the support ranks by exact F_2 elimination. Write u for the constant-row message variable, v_i for the others, and 2^{d_i} for their generator-column steps. Taking finite differences in the column parameters gives digit columns [z^{2^j}](1+z)^u product_i(((1+z)^{2^{d_i}v_i}-1)^{h_i}), for 0<=j<s and sum_i 2^{d_i}h_i<=2^j. Group by support {i:h_i>0}; each group vanishes when any supported v_i is zero, so the ranks add. Retain 51 independent original Gray coordinate columns per code and project all 131072 words onto them. This projection is injective on the span, so the kernel test is exact there: for every projected word x, reject it at the first c with x+c outside the projected code. Verify that exactly 256 translations survive for each code."
  }
}
