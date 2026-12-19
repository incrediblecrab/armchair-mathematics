[
  {
    "idea": "Subtract a common integral hive from the four-tableau near miss, tracking all ten doubled hives.",
    "why": "This is the smallest exact search: one explicit boundary and four choices of which base hive to remove. The reported evidence favors KTT; the seed itself does not meet the premise.",
    "compute": "For b=((7,5,4,3,3,3,1,0),(6,6,5,2,2),(12,10,5,5,5,5,3,2)), enumerate the hive sets S at b and T at 2b. Write s for rhombus slacks. Solve for a normalized integral hive G such that b−∂G is a partition triple, exactly three X in S satisfy s(X)≥s(G), and at least seven Y in T satisfy s(Y)≥2s(G). All comparisons are coordinatewise. Do not require the surviving doubles to include the previously identified exceptional hive.",
    "progress_signal": "Report b−∂G and the two survivor counts. They are exact: adding G or 2G embeds every residual hive back into S or T. Infeasibility excludes every common-hive subtraction from this seed as a scale-two witness."
  },
  {
    "idea": "Test two-corner Pieri channels of multiplicities two and one with a single mixed LR coefficient.",
    "why": "After the endpoint filter, one exact count either gives a counterexample or proves triangular stretching for that parameter at every scale.",
    "compute": "Take τ=(u^p,v^q), u>v>0, with corner removals α,β. Find A,B with c(A,B;α)=2 and c(A,B;β)=1, trying both orders. Pack A, one cell, and B from top to bottom at horizontal offsets B₁+1, B₁, and 0, with content τ. Compute L=c(2A,2B;α+β). Pieri gives H(1)=3 and H(2)=4+L.",
    "progress_signal": "L≥3 certifies failure. If L=2, write E=(A,B;α), F=(A,B;β). Hive addition gives c(kE+lF)≥k+1; completing to N(E+F), N=max(k,l), gives the reverse bound by coefficient-two stretching and the lattice sumset inequality. Summing the channels k+l=M gives exactly binom(M+2,2)."
  },
  {
    "idea": "Cut one row gap of an exact four-tableau fiber, then test the whole remaining rational fiber rather than a preselected doubled witness.",
    "why": "One maximal cut per discarded tableau and row interface covers every tighter cut that blocks that tableau there. Start with the conjugated near miss before generating costlier four-tableau seeds.",
    "compute": "Enumerate four base row-count arrays for the conjugated seed, then for base-four Pieri translates or sums of coefficient-two triples with nonparallel differences. Choose a discarded array E and three noncollinear survivors. With Pᵢⱼ(X) the number of row-i entries ≤j, put hᵣ(X)=maxⱼ(Pᵣ₊₁,ⱼ(X)−Pᵣ,ⱼ₋₁(X)). Lower only gap r to hᵣ(E)−1, preserving row lengths. Require valid partitions and survival of the other three arrays. Use rational LP to test containment in their triangle, including its affine hull.",
    "progress_signal": "No new base array can enter. An outside point of denominator q gives one scaled tableau beyond the binom(q+2,2) distinct survivor sums. If the maximal cut leaves exactly the triangle, no further gap contraction retaining those survivors and blocking E at r can work."
  },
  {
    "idea": "Conjugate distinct matched coefficient-two sums and cache the small row-repeated summand fibers.",
    "why": "The untransposed sums are excluded, but their conjugates retain the premise without inheriting the linear law. Each doubled test starts with only nine pair sums.",
    "compute": "Recover or regenerate spread-at-most-four rank-eight summands x,y with matching hive differences and verify c(x+y)=3. Set B=(x+y)′. Deduplicate targets and apply known exclusions to B, not to x+y. For m=2, then 3, enumerate the hives of each row-repeated summand Rₘx,Rₘy in common rank 8m. Each list has m+1 entries by coefficient-two stretching after conjugation. Count distinct coordinatewise sums; their boundary is (mB)′.",
    "progress_signal": "Seven sums at m=2 or eleven at m=3 certify excess. Retain x,y, the exhaustive base count, and the distinct sums. Fewer sums are inconclusive: the target fiber can contain hives that do not split."
  },
  {
    "idea": "Search the rank-eight triple-flag family whose stable quotient has dimension three.",
    "why": "Every stable base-three hit would refute KTT, including one with collinear base hives. Seven integer drops give a cheaper first pass than a general rank-eight boundary search.",
    "compute": "Use block lengths (2,2,2,2), (3,3,2), (3,3,2), allowing block reorderings. Normalize α,β,γ to last part zero; initially take drops 1 through 8. Set k=(|α|+|β|+|γ|)/8 and search (α,β,(k−γ₈,…,k−γ₁)) for integral k≥γ₁. Skip reported spread exclusions and proper Horn walls. The stable dimension is 24+21+21−63=3; do not assume stability from block lengths. On a base-three hit, compute the actual hive dimension by rational LP. For a cutoff-free extension, compute height-one Hilbert generators using height as the common lower bound on drops and strict stability margins.",
    "progress_signal": "Three exhaustively enumerated integral hives and four affinely independent rational hives certify failure. For dimension exactly three, exact counts at scales 2, 3, and 4 must include one differing from both predictions."
  },
  {
    "idea": "Glue two four-row skew blocks through a rectangular complement and count weighted intermediate labels.",
    "why": "This unifies the four-straight-block and four-overlapping-row-pair searches. A new label is not necessary: extra multiplicity at an existing label can already be decisive.",
    "compute": "Pack P=γ/α and Q=δ/β in disjoint column ranges with content (d,d,d,d). Start with connected four-row blocks of sizes 2d−1 and 2d+1 for d=6,…,9, or let each block consist of two overlapping row pairs. At scale m sum c(mα,η;mγ)c(mβ,η*;mδ) over labels of size m|P|, where η*=(md−η₄,…,md−η₁). For four straight factors grouped in pairs, use their two ordinary LR products in the same complement sum. Retain H(1)=3. With base contributions 2 and 1, test the mixed doubled label first.",
    "progress_signal": "The doubled endpoints contribute 3 and 1, so a mixed contribution ≥3 certifies H(2)≥7. An additional positive label beyond the endpoint and mixed labels also suffices. For two four-row blocks the degree is at most nine: three free label coordinates and three internal coordinates per hive. Exact interpolation decides survivors."
  },
  {
    "idea": "Test new four-site noncollinear patterns using a joint Hilbert basis of actual hives.",
    "why": "This targets the rank-eight realizability gap without rerunning the 64 closed triangles or assuming access to the historical records. It costs more than a seed test but can exclude a whole pattern without a size cutoff.",
    "compute": "Start with sites p,q,r,s=(2,2,4),(3,2,3),(2,3,3),(3,3,2). At m=2 or 3 take integral hives h₁,h₂,h₃ of common partition boundary b and z of boundary mb, with differences from h₁ or mh₁ supported on these sites. For (f₁,f₂,f₃)=(eₚ,e_q,−eₚ−e_q) and g=±(eᵣ−eₛ), impose fᵢ(hᵢ−hⱼ)≥t for i≠j and g(z−mhᵢ)≥t for all i. Compute the normalized cone's integral Hilbert basis and count the full base fiber at each t=1 generator.",
    "progress_signal": "Base count three gives exposed noncollinear vertices and an explicitly separated stretched hive. If every height-one generator has at least four base hives, adding the height-zero remainder preserves four distinct hives and excludes exactly the tested pattern, separator, and scale."
  },
  {
    "idea": "Use multiplicity-free rectangle–fat-hook products to reduce a complementary-channel search to counting labels.",
    "why": "Unlike general weighted gluing, every feasible label contributes exactly one at every scale. The label space has dimension at most five, independent of the packed diagram's height.",
    "compute": "Pack D₁=(a,a), D₂=(u^p,v^q), D₃=(b,b), D₄=(w^s,z^t) in disjoint column ranges, with total size 6L and content (L^6). Start with widths ≤8 and fat-hook heights 3 through 5. At scale m enumerate η inside ((mL)^6) of size m(|D₁|+|D₂|). Count it precisely when c(mD₁,mD₂;η) and c(mD₃,mD₄;η*) are positive, using the six-part rectangular complement. Keep parameters with three base labels.",
    "progress_signal": "The label list is an exact coefficient certificate. If neither law holds identically, some scale from 2 through 8 misses both: each polynomial difference has degree at most five and already vanishes at 0 and 1."
  },
  {
    "idea": "Screen sparse row interactions with exact horizontal-strip dynamic programming.",
    "why": "These are actual partition boundaries, not formal slacks. Sparse interactions keep individual counts inexpensive, though there are many parameters and no guaranteed base-three hit.",
    "compute": "For rank-eight μ=(u^p,v^q,0,…), 3≤u≤8, choose positive row lengths a totaling |μ|. Use gaps 0,1,2 at interfaces 1,2,5,6 and |μ| elsewhere; retain partitions ν=λ+a outside reported exclusions. Evaluate the signed Kostka sum with content Mν+ρ−w(Mλ+ρ), ρ=(7,…,0); only permutations within the two interacting triples contribute. A positive-sum alternative packs rectangles (a,a),(b,b) and five rows rᵢ with content (L^4), a+b=L−1 and Σrᵢ=2L+2: count strip chains from (Mb,Mb) to (ML,ML,M(L−a),M(L−a)) with steps Mrᵢ.",
    "progress_signal": "Filter on the exact total H(1)=3, not an individual Kostka term. Test H(2) first; interpolation through degree 21 for the rank-eight family or 12 for the five-strip family resolves each retained parameter."
  },
  {
    "idea": "Search short parity dependencies among ordinary integral hive generators for a nonsplitting doubled hive.",
    "why": "This targets scale-two failure directly without completing the doubled Hilbert basis. Short dependencies are an exact first pass; a negative Pieri-only search is not a general exclusion.",
    "compute": "Start with the unique rank-eight hives of ((1^p),(1^q),(2^j,1^(p+q−2j))) for valid p,q,j. Enumerate minimal submultisets with even padded boundary, shortest first. Sum the actual hives to Z, halve the boundary to b, and exhaustively enumerate its base hives. For exactly three noncollinear hives A,B,C, compare Z with their six doubled pair sums. Expand the ordinary generator list only after testing the short Pieri dependencies.",
    "progress_signal": "A mismatch gives seven explicit doubled hives at b. With a full ordinary generating set the reduction loses no noncollinear scale-two witness: some minimal even-boundary subsum must fail to split, and saturation plus hive addition bounds its base count by the original three."
  }
]
