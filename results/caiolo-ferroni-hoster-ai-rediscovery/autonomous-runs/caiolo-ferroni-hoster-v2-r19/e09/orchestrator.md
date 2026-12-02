{
  "action": "deepen",
  "reason": "The rank-three exclusion assumes N is simple. Two lines of a nonsimple rank-three matroid can share a large parallel class, so two actual 12-element lines can coexist on 15 elements. Simplifying N before dualizing would discard the resulting series extensions in N*. This tests the mechanism behind the fractional near-miss without treating its histogram as realizable.",
  "hypothesis": {
    "idea": "Test M=N* where N is a rank-three pencil with a central parallel class of size a and b_i distinct peripheral points on its ith line. Start with (a;b₁,b₂)=(9;3,3): both lines have size 12, their complements are disjoint three-element circuits of M, and M has rank 12.",
    "why": "The shared class creates a rank-one contribution absent from the simple histogram formula. It may offset the two long-line contributions, but the balance can be varied exactly: on 15 elements, set b₁=12−a and partition the remaining three points as 3, 2+1, or 1+1+1. This keeps the first line at size 12 while varying the others.",
    "compute": "Realize the central columns as copies of (0,0,1) and peripheral column ij as (1,i,t_ij) over a rational function field with independent t_ij. For subset counts y₀,y₁,…, let s=1[y₀>0]+Σ_{i≥1}y_i and k=#{i≥1:y_i>0}; then rk_N(Y)=min(s,1+min(2,k)). Use rk_M(X)=|X|−3+rk_N(E\\X), retain flat count vectors by the single-element rank-increase test, and compute QH*=R with orbit multiplicities ∏ᵢ binom(y_i−x_i+ b_i−y_i,y_i−x_i)=∏ᵢ binom(b_i−x_i,y_i−x_i), where b₀=a. Test the 15-element profiles first, then vary a and the petal sizes independently. Certify any failure by reporting the integer gamma polynomial and an exact Sturm count on its square-free part; do not reuse the simple-matroid histogram formula."
  }
}
