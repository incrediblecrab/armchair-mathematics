[
  {
    "idea": "Finish the 18-cell A×A search at q=16, k=r=6, then reuse it for cell-dependent top-bit lifts. Take A=(000,011,101,110,111), g_ij=(A_i,A_j), and total cap 186. For lifts, use M_ij=4B_ij+3 on 18 cells, 0≤B_ij≤3, ΣB_ij=33, and replace g_ij by g_ij+8H_ij with H_ij∈F₂⁶. This includes all three proposed twist cap multisets.",
    "why": "This starts at the log’s highest-priority gap: b=33,34 and the 397,000 supports not fully covered at b=35. A missed margin-bank witness is not a failure. Conversely, an untwisted witness excludes all lifts only if its selected counts are even.",
    "compute": "For untwisted survivors, enumerate all margins of total 96 congruent on each side to an independent multiple of (−1,1,1,1,−2) mod 16. Test integral flow under M. For lifts write X=E+2Y with binary mask E; Y has caps 2B+1 independent of E. By margin enumeration and flow, tabulate K_E consisting of all (ΣEg+2ΣYg)/8 mod 2 for |Y|=(96−|E|)/2 and coordinatewise integral quotients. Test E=∅ first, then seek H with XOR_E H outside K_E for every E.",
    "progress_signal": "An unblocked margin pair reconstructs a witness. For lifts, 0∈K_∅ rejects a placement without searching labels. An explicit M,H avoiding every attainable carry certifies N₉₆=0."
  },
  {
    "idea": "Test the mixed transport circuit A×B at q=16, k=r=6, with A as above and B=(0,e₁,e₂,e₃,(1,4,8)). On {0,1,2}²∪{3,4}² permute seven caps 15, four 11 and two 7. On (0,3),(1,3),(2,4),(3,0),(4,1) permute 7,7,3,3,3; all other caps are zero.",
    "why": "Only 257,400 distinct cap placements occur before symmetry reduction. The right circuit has a different dependence modulo 16, so the existing A×A covers do not dispose of it. Each placement still has a cheap exact cut test.",
    "compute": "Enumerate cap-bounded margins R,C of total 96 with R≡s(−1,1,1,1,−2) and C≡t(12,−1,−4,−8,1) mod 16, independently. For each pair test all 32 row subsets I for R(I)≤Σ_j min(C_j,Σ_{i∈I}M_ij).",
    "progress_signal": "One passing pair gives an integral selection. A specific placement with a violated cut recorded for every admissible pair certifies N₉₆=0."
  },
  {
    "idea": "Use full link transfer on the unresolved q=16, r=k=5 cyclic atoms before enlarging to two triangles sharing height c. On each triangle orient c→x→y→c, with private x,y, and use (u,v,u+v) where u=e_i+s e_j, v=u+e_j. Caps are (15,15,1) on the first two links and (7,7,1) or (8,7,1) on the last, giving block lengths 77 and 78. Change each right-hand term’s height h to dh+z, d∈{4,8}.",
    "why": "The original five-link search missed length 80 with a restricted prefix/suffix bank. Full transfer tests the partially selected fifth link directly. For the triangle variant, the same block tables test every relative translation without recomputation.",
    "compute": "For the cycle, convolve all capped link choices, retaining length and boundary residues until closure. For each triangle compute F(t,h), the indexed count with both private sums zero, using binomial weights. For every 2≤t≤77 and h,w with F_L(t,h)F_R(80−t,w)>0, strike out all z satisfying (80−t)z≡−h−dw mod 16.",
    "progress_signal": "A length-80 profile settles a previously missed cycle parameter positively. For the joined family, a surviving z together with d and the six link parameters certifies N₈₀=0; striking out every z rejects that parameter pair."
  },
  {
    "idea": "Merge the rank-five Boolean lift searches into one parity-table calculation. At q=8 use seven copies of each of ten Boolean vertices disjoint from the five basis singletons, twisting only the heavy vertices by 4h. At q=16 use 15 copies each of e_i and 1−e_i, plus singletons 0 and e_j+e₅ for j=1,…,4; twist the complements and singletons by 8h.",
    "why": "The q=8 search can start with the 6,877 supports left by the reported modulus-four scaling test. The q=16 seed provably has no all-even witness: after halving, the complement count V must be 0 mod 8, forcing equality of each basis/complement count and hence V=20. Both cases need only small quotient-group tables.",
    "compute": "For base vectors g of odd caps m_g, precompute D_l={Σy_g g mod q/2 : Σy_g=l, 0≤y_g≤⌊m_g/2⌋}. Enumerate binary masks E with even size and coordinatewise even G_E=Σ_E g. Set l=(5q−|E|)/2. A mask gives a witness exactly when −G_E/2−(q/4)Σ_E h belongs to D_l, with h=0 on fixed types. Solve the resulting finite constraints on the free binary labels.",
    "progress_signal": "Test the empty mask and masks involving only fixed types first. A support and label table failing membership for every eligible mask certifies N₅q=0; an unlifted Boolean identity alone does not reject the lifts."
  },
  {
    "idea": "Test the thinned graph core at q=9, r=5, k=6. Use eight copies of (0,1), and for each j=1,…,4 use eight (e_j,0) and four (e_j,1). Add five fibers (v_i,h_i) of caps (8,8,8,7,7), with distinct Boolean v_i of weight at least two, at least one of weight at least three.",
    "why": "Every parameter has length 94 and avoids nine-term zero sums. It also rules out all 54-term repairs using at most five marks. Each remaining mark profile imposes a constraint on just one linear combination of the five heights.",
    "compute": "For each capped mark profile t enumerate l_j∈[0,12] congruent to −Σ_i t_i(v_i)_j mod 9. Put d=54−Σt_i−Σl_j and retain 0≤d≤8. A profile works exactly when −Σt_i h_i mod 9 occurs in the integer interval [d+Σmax(0,l_j−8), d+Σmin(4,l_j)]. Cache these forbidden height residues by t before searching h.",
    "progress_signal": "One interval hit rules out a height assignment. An explicit choice of the five fibers and heights avoiding every cached residue certifies N₅₄=0, not merely N₉=0."
  },
  {
    "idea": "Unify the partially reflected q=8, r=6, k=7 products. Use cells (A_i,A_j), reflecting A_i to 111−A_i in a designated column set F. Test the supplied 98-term seed after transposition with F={1,2,3}, and the uniform family of 14 cap-seven cells with F={1,4}.",
    "why": "Reflection by column preserves the automatic eight-term exclusion but invalidates ordinary row-margin tests. Complementing the selected counts in reflected columns restores a single exact transport problem. The explicit seed is cheaper to test than enumerating uniform supports.",
    "compute": "Let m_j=Σ_i M_ij. Enumerate bounded C of total 56 with ΣC_jA_j=0 mod 8. Set D_j=m_j−C_j on F and D_j=C_j otherwise. Enumerate bounded R of total ΣD_j with ΣR_iA_i≡Σ_{j∈F,i}M_ijA_i−(Σ_{j∈F}C_j)111 mod 8. Test integral flow with margins R,D and caps M.",
    "progress_signal": "Undoing the complement in one feasible flow gives 56 indexed positions to select. A failed cut for every retained pair certifies N₅₆=0 for that cap matrix."
  },
  {
    "idea": "Combine the q=9, r=5, k=6 height-labelled Boolean grids in one two-slice search. Start with the 12 off-diagonal cells of (00,01,10,11)², one height per cell, cap six at (00,01) and eight elsewhere. Then try six four-bit vertices per first-bit slice, one of cap seven and five of cap eight, splitting each cap between heights differing by a unit in slice 0 and by 3 or 6 in slice 1.",
    "why": "Every Boolean fiber has cap below nine, so all candidates pass the short-sum filter. Only five length splits can contribute to the target. The single-height grid is the cheaper first test.",
    "compute": "First reject any parameter admitting 18 terms summing to zero mod 3 under caps ⌊m_g/3⌋: tripling gives 54 terms mod 9. Otherwise compute F_b(t,s), the binomial-weighted indexed count in slice b at length t and residue s in the other three Boolean coordinates and height. Evaluate Σ_n Σ_s F₀(54−n,s)F₁(n,−s) for n=9,18,27,36,45.",
    "progress_signal": "Disjoint opposite-residue supports at all five splits certify N₅₄=0 for the specified fibers. A single overlap reconstructs a witness and rejects the parameter."
  },
  {
    "idea": "Test the q=16, r=k=7 shared-height simplex blocks. Use left projections 0,e₁,e₂ with tag 0 and right projections 0,f₁,f₂,f₃ with tag 1 in separate coordinate spaces. Put 15 height-zero terms at each projection, 15 height-eight terms at each nonorigin, and 3 and 4 height-one terms at the respective origins. Add five copies of each (e_i,f_j,τ_ij,−1+8ε_ij).",
    "why": "The length is 217. No selection whose marks form a matching can reach 112, independently of the tags. There are only 6⁶ mark profiles, and the total selected at the two height-one origins is fixed by the mark count modulo eight.",
    "compute": "For mark counts x put t=Σx. Enumerate cap-bounded block totals n summing to 112−t, each nonorigin total congruent to minus its incident load mod 16, and require Σ_right n+Στx≡0 mod 16. Upper counts u at each projection range from max(0,n−15) to min(n,upper cap). Require the origin upper counts to sum to t mod 8 in [0,7], then test Σ_origin u+8Σ_nonorigin u−t+8Σεx≡0 mod 16.",
    "progress_signal": "A feasible interval choice yields a full profile. An explicit tag and bit table with no feasible choice across all mark profiles certifies N₁₁₂=0."
  },
  {
    "idea": "Test the q=25, r=5, k=6 heavy/light simplex. In coordinates (u,b,h), take heavy (u,h)=(000,0),(100,0),(010,0),(001,0),(111,1), with caps at b=0,1 of (22,22) for the first three and (22,23) for the last two. At each of the six (u,b) with weight-two u use two distinct heights of cap four each.",
    "why": "This tests an odd prime other than three. The 270-term family has neither a 25-term zero sum nor a heavy-only 150-term zero sum; light caps below five therefore block every fivefold-scaled witness. The cost is dominated by light profiles, not the heavy completion.",
    "compute": "Deduplicate light profiles by length m, bit sum s mod 25 and (u,h)-sum z mod 25. For each key solve Σn_i=150−m and Σn_i(u_i,h_i)≡−z mod 25 within the heavy caps. The augmented heavy simplex is unimodular, leaving at most two choices per total n_i. With pair caps (a_i,c_i), accept exactly if [Σmax(0,n_i−a_i),Σmin(c_i,n_i)] contains −s mod 25.",
    "progress_signal": "One accepted key and its stored profile rule out the light heights. An explicit height table with every key rejected certifies N₁₅₀=0."
  },
  {
    "idea": "Split the seven non-cross edges of K₂,₄ inside K₆ at q=9, r=k=5. Let b_e be edge incidence with coordinate six deleted. Use eight copies of one lift b_e+3h on each cross edge; on every other edge use two copies of one lift and one of a distinct lift. Tags lie in F₃⁵.",
    "why": "The length is 85 and the ordinary K₆ exclusion does not cover independently tagged edges. No selection divisible by three in every type can work: after division it would need 15 cross edges, but the four leaves admit at most 12 with degrees divisible by three. Mixed residues are the expensive part.",
    "compute": "Precompute W_L={Σy_e b_e mod 3 : cross edges only, 0≤y_e≤2, Σy_e=L}. Enumerate residual counts 0≤u_i≤min(2,cap_i) with L=(45−Σu_i)/3 a nonnegative integer and Σu_i b_i coordinatewise divisible by three. Put c=(Σu_i b_i)/3 mod 3. Require −c−Σu_i h_i outside W_L for every retained u. Cross-edge cap eight makes the y caps independent of u.",
    "progress_signal": "A residual constraint using only assigned tags can prune every extension of those tags. A complete tag table passing all nonmembership tests certifies N₄₅=0; the fully divisible obstruction alone does not."
  }
]
