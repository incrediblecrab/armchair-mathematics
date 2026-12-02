[
  {
    "idea": "Bucket leaf moves across a subdivided bridge, starting at order 21.",
    "why": "One table of rooted pieces tests many pairs without constructing every output tree. The logged exclusion applies to bridge length d=1; already d=2 tests a combination of two root-color moments.",
    "compute": "Throughout, use L(z^j)=1/(1−q^j), B_U=z∏_V(S_V−B_V) over root children, S_U=L(B_U), and D_n=∏_{j=1}^n(1−q^j). Start with rooted orders 8–13, d=2,…,6, and n=|A|+|B|+d≥21. Set h₁=z, h_{d+1}=z(L(h_d)−h_d), and M_d(U)=L(B_U h_d). Bucket by M_d(U)/S_U: the full leaf-move difference is S_A M_d(B)−S_B M_d(A). Also test the specified order-25 bin hosts EEM|EEM|ND and EEM|EEN|MD for d=2,…,12.",
    "progress_signal": "Count ties surviving q=3 and q=243 modulo 998244353; change evaluation point rather than discard a piece with an undefined ratio. For every search below, a nonzero valid residue of the full difference rejects the pair. A counterexample requires explicit trees, distinct canonical unrooted codes, and identical integer numerators D_n S_T. None is reported in the log."
  },
  {
    "idea": "Use one central-edge determinant sieve for bundle swaps and four-block switches.",
    "why": "The equal-hub-color subtraction cancels exactly, so two values per context suffice. The bundle search starts at order 22 and is not the logged switch among four rooted seven-vertex types.",
    "compute": "For a rooted context C and limb bundle P, put K(C,P)=L(B_C∏_{U∈P}(S_U−B_U)). Across adjacent context roots C,E, swapping P,Q gives difference K(C,P)K(E,Q)−K(C,Q)K(E,P). Start with contexts consisting of a hub carrying limbs of total order m=3,…,9, each limb of order at most 5. Let P contain an end-rooted three-vertex path and a center-rooted four-vertex star; Q reroots them at the middle and a leaf. Bucket contexts by K(C,P)/K(C,Q) within each m. Singleton bundles give the same determinant test for the proposed deletion-site path swap and equal-half four-block switch, both starting at order 28.",
    "progress_signal": "Retain distinct contexts with matching ratios at both points and test their cross-product without division. A zero determinant tests the full specialization, not merely the one-source or few-cut contributions."
  },
  {
    "idea": "Compare block chains whose words have matching interval compositions at every length.",
    "why": "The first pair has only 24 vertices yet matches every contribution with one contiguous run of forced joining edges. This removes the interval-length cutoff in the earlier de Bruijn search.",
    "compute": "For nonpalindromic binary s,t of lengths 2–4, compare s t₁ s ⋯ t_k s with the word obtained by reversing t alone. Start with 01001101 versus 01101001. Use three-vertex paths rooted at the middle for 0 and end for 1, joining successive roots. Set F₀=1 and F_j=Σ_{i=0}^{j−1}F_i(−1)^{j−i−1}L(B₀^a B₁^b), where a,b count letters in positions i+1,…,j. F_j is the full value of the prefix. The same computation can screen the larger reflected-complement words u rev(complement(u)) without retesting the logged chains u alone.",
    "progress_signal": "For the interleaved pairs, any discrepancy must involve at least two disjoint forced runs. Compare the final F values; distinct words up to reversal give distinct tree codes because cuts into two multiples of three recover exactly the joining edges."
  },
  {
    "idea": "Trade triples of five-vertex limbs to cancel every contribution with at most two sources.",
    "why": "This directly targets the multiple-source obstruction in the logged bin experiments. The two triple systems have the same label multiplicities and the same pairs sharing a bin. With at most two sources, at most two limbs are exceptional; every source-free limb points outward and has the same dependence on bin color as any other limb of its size.",
    "compute": "Assign six distinct rooted five-vertex types to labels 1–6. Compare hub bins 123,145,246,356 against 124,135,236,456. Cache b_I=z∏_{i∈I}(S_i−B_i) and compute L(z∏_I(L(b_I)−b_I)) for each side. The labels can be viewed as edges of K₄: one side consists of its stars, the other of its triangles.",
    "progress_signal": "There are only 1,260 unordered comparisons after symmetry: choose six of nine rooted types, then take 6!/48 assignments modulo tetrahedron symmetries and side exchange. The unique centroid recovers the bins, so a full two-point survivor merits an exact D₆₅ comparison."
  },
  {
    "idea": "Build recursive block pairs matching through three, then seven, arbitrary edge cuts.",
    "why": "Unlike a cancellation confined to designated joining edges, this matches all cut locations. The first two candidates are explicit and inexpensive to screen.",
    "compute": "Join the middle- and end-rooted three-vertex paths at their roots. Call this six-vertex tree rooted at either join endpoint A and B. Form A–A–o–B–B versus A–B–o–A–B, joining block roots and rooting both outputs at the singleton o. Repeat with those outputs as inputs. Compare the full rooted-recurrence values at orders 25 and 101.",
    "progress_signal": "The seed rooted profiles agree through one cut. Agreement through k cuts gives agreement through 2k+1 after the construction: at most one block can exceed k cuts, and reflection matches that block. Test both levels independently; a nonzero order-25 difference does not reject the order-101 pair."
  },
  {
    "idea": "Test adjacent leaf moves after identical block chains enlarge both rooted pieces beyond order 19.",
    "why": "This retains the cheap adjacent-move determinant without repeating its excluded range. The common chain also forces cancellation through degree m−1 when forced equalities on its m joins are marked.",
    "compute": "Take three copies of a three-vertex path with middle x and endpoint y, linked by y₁–u–x₂ and y₂–v–x₃. Initialize f,g as the messages rooted at u,v. For each binary word of length m=3,…,8, append the same sequence of middle- or end-rooted three-vertex paths to both halves. For each block update f←B_block(L(f)−f), and likewise for g. Join the final roots and move one leaf between them. The full difference is L(f)L(zg)−L(g)L(zf).",
    "progress_signal": "There are 504 words, with half-orders 20–35. Screen all full determinants; a surviving word specifies both trees and the exact comparison order n=23+6m."
  },
  {
    "idea": "Regroup four equal-mass bins using matching power sums through degree three.",
    "why": "Six parameter values suffice for the proposed search. The cancellation concerns interactions of up to three changed limb attachments regardless of how many sources the coloring has.",
    "compute": "Give each bin r=7,…,12 three-vertex paths. The end-rooted counts are K=(0,3,4,7) versus K′=(1,1,6,6); root the remaining paths at the middle. Let F,G be S−B for the middle and end rootings. Set H_k=z F^(r−k)(F+t(G−F))^k and P_K(t)=L(z∏_{k∈K}(L(H_k)−H_k)). Compare P_K(1) and P_K′(1) at n=12r+5.",
    "progress_signal": "The coefficients through t³ must agree: each is symmetric in the bin counts of degree at most its t-degree, and both lists have power sums 14, 74, 434. A difference at t⁴ alone does not reject a pair; a difference at t=1 does."
  },
  {
    "idea": "Route arms by parity, starting with the 81-vertex spider before testing larger variants.",
    "why": "Parity removes the three-matching-edge-omission distinction that separated every logged routing pair. If every pair at depth i is contracted, flipping bit i exchanges the parity classes without changing component sizes.",
    "compute": "Use one hub and eight arms indexed by the even four-bit words versus the odd words. Each arm has five pairs a_i–b_i; enter at a_i and leave for a_{i+1} from a_i for bit 0 or b_i for bit 1. For each parity class W compute L(z∏_{w∈W}(S_w−B_w)). Reuse arm messages for the 82-vertex matched-hub version by replacing z with z((1−q)⁻¹−z) outside the product. Binary-tip and parity-marked hosts are larger follow-ons. For the proposed bouquet move on adjacent 73-vertex parity hosts E,O, test F_r(E)S_O−S_E F_r(O), with F_r(U)=L(((1−q)⁻¹−z)^r B_U) and r=1,…,4.",
    "progress_signal": "Agreement below four omissions is guaranteed, not a search hit. Screen with all omission variables set to one. Separation of the bare spiders does not by itself reject the matched-hub or bouquet tests."
  },
  {
    "idea": "Equalize original degrees in the two subdivided cores already known to match on two core colors.",
    "why": "Only the unadorned subdivisions were excluded. The new attachments preserve the two-color-core tie while changing the contributions from three or more core colors.",
    "compute": "Use five-vertex paths carrying leaf counts (2,2,0,1,1) and (2,0,1,2,1). Subdivide every edge of each resulting core H once. At every original vertex v attach 4−deg_H(v) paths of length ℓ, for ℓ=1,2,3. Compute the full values by the rooted recurrence at orders 45, 69, 93.",
    "progress_signal": "The degree-four vertices recover the original cores by distance-two adjacency, so nonisomorphism persists. Any full difference comes from at least three core colors; only a full tie advances to numerator comparison."
  },
  {
    "idea": "Nest balanced switches so a discrepancy must involve all four original path-rooting pairs.",
    "why": "This gives one low-cost order-87 test with a fourth-order cancellation. The order-17 intermediate is only a building block, not a candidate.",
    "compute": "Let J add a parent above two roots. Switch pairs (A₀,A₁),(C₀,C₁) by forming J(J(A₀,C₀),J(A₁,C₁)) versus J(J(A₀,C₁),J(A₁,C₀)). Use end versus second-vertex rootings of paths of orders 3,4,5,6. Switch the 3,4 pairs and the 5,6 pairs separately, then switch the two resulting pairs. Compute the final full messages and compare their L values.",
    "progress_signal": "Mark forced equalities only at the original path attachments by u. Each switch difference is bilinear in its two input differences, so the final pair agrees through u³. The decisive comparison is at u=1 on the final trees, not on either intermediate pair."
  }
]
