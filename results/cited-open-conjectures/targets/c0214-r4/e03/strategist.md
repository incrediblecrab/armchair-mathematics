[
  {
    "idea": "Test truncated staircases with one maximum above five incomparable minima: λ=(N,N−1,…,N−r+1), r∈{7,8}, and μ has four parts with μ₄=2, successive gaps in {2,3}, and N−μ₁∈{3,5}. Keep N≥12.",
    "why": "Summing over the value at a unique maximum can turn a positive polynomial into one with a negative linear coefficient: [t]Σ_{s=1}^t s⁴=−1/30. The four-element antichain giving s⁴ is only a comparison, not a shifted-shape counterexample. These legal shapes test whether the effect survives the relations between the five minima and the maximum.",
    "compute": "Delete the maximum (r,N) to obtain Q. Count strict ideal chains d_k from ∅ to Q by iterating Z_Q−I; N≤16, so there are at most 65,536 ideal states. Conditioning on the maximum gives P(t)=Σ_k d_k binom(t+1,k+1), hence [t]P=Σ_{k≥1}(−1)^(k−1)d_k/[k(k+1)].",
    "progress_signal": "The decisive comparison is whether the even-k weighted sum exceeds the odd-k sum. If it does, λ, μ and the integer vector d certify negativity directly; the full shape’s strict-chain counts are c_k=d_k+d_{k−1}, with out-of-range terms zero."
  },
  {
    "idea": "Join a rectangle to a shifted shape by one cover, with neither side a chain. Use lower shapes B=C/ν with ν=(4,2) and C either (8,6,4,3,1) or (8,7,4,3,1).",
    "why": "The two lower shapes differ by one cell, directly below the top-right cell y. That changes y from maximal to nonmaximal. A rectangular cap tests how this change affects the bridge inequality without reducing to the attached-row calculation.",
    "compute": "Take h∈{2,3,4}, w∈{3,6,9}, c=8+h. Prepend the h parts c+w−i to C and c−i to ν, for i=1,…,h. The resulting h-by-w rectangle A has just one cover into B: its bottom-left cell x lies above y. For entries 0,…,t−1 compute P(t)=Σ_s count_A(x=s)·count_B(y≥s). For either block D and marked cell z, count_D(z≥s)=Σ_{I:z∉I} P_I(s)P_{D∖I}(t−s), over ideals I; consecutive differences give counts for equality. Evaluate through t=|A|+|B|.",
    "progress_signal": "Compare the two exact linear coefficients at each fixed (h,w). A sign change isolates the effect of the added cell. Certify any negative using the forward differences c_k of the allowed-filling count P at zero, not the count violating the bridge."
  },
  {
    "idea": "Test three long rows with exactly two surviving diagonal cells and broad overlaps: λ=(A,B,C), μ=(M). Use B∈{10,16,24,32}, A∈{B+2,2B}, C∈{3,⌊B/2⌋,B−2}, and M∈{2,⌊B/2⌋,B−3}.",
    "why": "Deleting (2,2) leaves an ordinary skew shape. Fixing its deleted entry at u gives rows 2 and 3 a common lower bound u while row 1 remains unrestricted. Ordinary skew positivity does not by itself control this sum of counts with different row bounds. Every top-row overlap here is at least four columns.",
    "compute": "Set α=(A,B+1,C+2), β=(M,2,2), and l=(0,u,u). For each t≥1 sum over 0≤u<t the 3-by-3 nonintersecting-path determinant with entry (i,j) equal to binom(t−1−l_j+α_i−β_j, α_i−β_j−i+j), taking impossible path counts as zero. Use P(0)=0 and evaluate through t=A+B+C−M. This tests all 72 parameter choices with determinants of fixed size.",
    "progress_signal": "Recover c_k by forward differences and test Σ_k(−1)^(k−1)c_k/k exactly. Recount any negative by strict-partition chains independently of the determinant. If all are nonnegative, that excludes linear witnesses on this grid through outer width 64; the evidence would still favor positivity, not prove it."
  }
]
