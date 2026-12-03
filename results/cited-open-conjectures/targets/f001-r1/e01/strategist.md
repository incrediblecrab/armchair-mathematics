[
  {
    "idea": "Test long staircases just inside the dominance boundary. Take λ=2(n−1,n−2,…,0), 8≤n≤64, and α_i=λ_i+d_{i−1}−d_i. Set d_0=d_n=0, d_1=d_{n−1}=2, and fill the interior by repeating any word of length at most four over {2,3}.",
    "why": "Adjacent transpositions compete here. For two neighboring cuts of width two, a flow sending two units along each adjacent edge contributes (1+t)^2 before swaps. Either swap contributes −t(1+t), but both cannot occur together. This gives a local subtotal 1−t²; the test asks whether repetition can make that deficit survive the other flows.",
    "compute": "Expand the defining symmetrization in y_i=x_{i+1}/x_i. Since every d_i≤3 and each gap is two, a contributing permutation can only be a matching M of adjacent swaps: any other permutation loses at least four in some prefix sum. For each matching extract the coefficient with cut totals d_i−2·1_{i∈M}. For edge (a,b), put z=y_a⋯y_{b−1}; its factor is (1+tz)/(1−z), replaced by −(t+z)/(1−z) on swapped edges. Sum matchings and flows together by a left-to-right transfer: at most three units cross a cut, so retain their multiplicities by source, distinguish the newest source, and flag whether the last cut was swapped.",
    "progress_signal": "Record the first (n, interior word, k) with a negative coefficient after summing all flows and matchings. A negative local subtotal alone does not count."
  },
  {
    "idea": "Look near the outer weight boundary of the top t-degrees. For n=7,…,10 take ρ=(n−1,…,0), λ=2ρ, N=n(n−1)/2, and k=N−r for r=4,5,6. Test α=(n−1,…,n−1)+δ for decreasing integral δ of sum zero and positive mass Σ max(δ_i,0) equal to r−1 or r−2.",
    "why": "The known rank-six negative Schur term occurs at r=4 and positive mass three. At codegree r no contributing highest weight has positive mass above r after centering, so a target just below that boundary has relatively few higher weights available to compensate a negative Schur coefficient.",
    "compute": "Choose the r numerator factors contributing x_i instead of t x_j. For their edge set E form v=ρ+Σ_{(i,j)∈E}(e_i−e_j). Discard repeated entries; otherwise sort v decreasingly and add the sorting sign to the bucket γ=(n−1,…,n−1)+sort(v)−ρ. This is Vandermonde straightening of the defining numerator. For each α sum bucket(γ)·K_{γ,α}, computing the Kostka numbers by fixed-content interlacing recursion. The largest edge-set pass has only C(45,6)=8,145,060 cases.",
    "progress_signal": "Compare the positive and negative Kostka-weighted bucket totals. Their signed difference is the exact monomial coefficient; retain (n,α,k) only if that difference is negative."
  },
  {
    "idea": "Target a fourfold tie in Hall–Littlewood branching rather than a negative Schur term. Use n=7, λ_7=0, and gaps all two except one gap of three or four. Write λ=(a_1,a_2,a_3,c,b_1,b_2,b_3). For each π in S_3 test α=(c,c,c,c,a_1+b_{π(1)}−c,a_2+b_{π(2)}−c,a_3+b_{π(3)}−c).",
    "why": "These contents guarantee a specific signed chain: successively delete a matched pair above and below c and insert another c. Each step interlaces, ending at (c,c,c,c). The multiplicity of c rises from one to four, giving the chain weight (1−t²)(1+t³)(1−t⁴). Changing the exceptional gap and pairing changes the competing chains without losing this negative contribution.",
    "compute": "For the 72 gap-and-pairing choices, memoize the exact branching sum over interlacing rows of length at most j and size α_1+⋯+α_j. A transition from upper row ν to lower row μ has factor ∏(1−(−t)^{m_h(μ)}) over positive h with m_h(μ)=m_h(ν)+1, where m_h counts parts equal to h. Accumulate the entire integer polynomial, tagging whether the length-four stage equals (c,c,c,c).",
    "progress_signal": "Compare the tagged and untagged totals degree by degree. A negative coefficient in their sum gives λ, α, k and its exact value; if all sums are nonnegative, the full 72-case family is excluded."
  }
]
