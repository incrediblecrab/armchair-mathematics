[
  {
    "idea": "Search two to six layers below the longest element in type B₇, with J omitting s₂ and s₃ (s₇ is the sign change).",
    "why": "The B-type coatom in Table 1 has a positive simple-left ascent, which cannot be filtered out. Moving the top down several layers can remove that witness. Near the longest element, zero defect has an exact test involving only a few missing reflections.",
    "compute": "Write w=w₀v and x=w₀u with v≤u minimal right representatives. Enumerate the 840 such representatives and all v with 2≤ℓ(v)≤6. Set h_v(u)=#{t∈T : v≰tu}, using all 49 signed reflections. Order reversal gives q_w(x)=ℓ(v)−h_v(u) and ℓ(w)=49−ℓ(v). For eligibility test tu itself for minimality, not its coset projection.",
    "progress_signal": "Find v≤p<u with h_v(p)<h_v(u)=ℓ(v). This is a counterexample exactly when every minimal tu with v≤tu<u has h_v(tu)=ℓ(v). Output v,u,p and that complete neighbor table; the positive witness is w₀p."
  },
  {
    "idea": "Search affine G₂ with J the finite G₂ nodes, retaining all orientations of translation tops rather than only dominant ones.",
    "why": "Long and short coroot strings contribute separately to the full degree. A reflection can reach a positive lattice point without carrying the maximal alcove over the source to the maximal alcove over the target. Corollary 1.6 does not cover this quotient.",
    "compute": "Let x_μ=max(t_μW_J). Take w=x_λ for λ=aα₁∨+bα₂∨ with |a|,|b|≤4 and ℓ(t_λ)≤32. Compute P={y(0):y≤w} by right-to-left subword recursion on lattice points. Then d_w(x_μ)=6+#{(α,k): α a positive finite root, k a nonzero integer, μ+kα∨∈P}. The six internal reflections fix μ. For each other endpoint ν=μ+kα∨, test whether the actual affine reflection sends x_μ to x_ν.",
    "progress_signal": "At a zero-defect x_μ, identify a positive x_ν above it by a Bruhat subword test. Record λ, μ, ν, and the long- and short-root degree counts for every eligible upward endpoint. A hit requires every eligible total to equal ℓ(w), not merely that one positive endpoint was missed."
  },
  {
    "idea": "Test whether two commuting descent requirements can eliminate different witnesses in a rank-four group with overlapping affine A₂ subgroups.",
    "why": "Take generators a,b,c,d with m_cd=2 and every other off-diagonal exponent 3. The affine triples abc and abd share a,b. With J={c,d}, a positive neighbor retaining only c and another retaining only d would pass both singleton tests separately, yet neither would witness the assertion for J.",
    "compute": "Form v from three or four blocks in {abc,bac,abd,bad}, using both c and d, and take w=max(vW_J). These tops have length at most 14. Build each full subword ideal using integral simple-root matrices. At every vertex delete each position of one reduced word, keeping nonreduced deletion products too, to enumerate all downward reflection edges. Count degrees at both ends and propagate a positive witness downward along covers.",
    "progress_signal": "For each zero-defect x with both right descents and a positive witness above, tabulate the positive upward neighbors by which of c,d remain right descents. The distinctive hit has both singleton classes nonempty and the {c,d} class empty. Output reduced words for x,w and the positive witness, with full degrees for them and every eligible upward neighbor."
  }
]
