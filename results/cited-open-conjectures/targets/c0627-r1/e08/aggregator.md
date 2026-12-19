[
  {
    "idea": "Start with the binary height search at q=4, r=6, k=7. Set v₁,…,v₅=e₁,…,e₅ and v₆=0. Use the 14 edge projections vᵢ+vⱼ of K₆ minus edge 56 with cap 3, and four distinct weight-three projections with cap 1. Give each type height aᵥ+2wᵥ for bits aᵥ,wᵥ.",
    "why": "The length is exactly 46. Distinct Boolean projections and caps below four force N₄=0. The only all-even 28-term profile takes two of every edge and fails in projection. For each low-height assignment a, one binary linear system decides every high-height assignment w.",
    "compute": "Write x=D+2Y, with D a subset of all types and Y a subset of the edges, allowing overlap. Tabulate the 2¹⁴ subsets Y by size, projected sum mod 2, and height sum b=Σ_Y a mod 2. For each D with integral m=(28−|D|)/2 and even sums Σ_D v and Σ_D a, query size m and projection −(Σ_D v)/2 mod 2. For each returned b impose D·w=1+b+(Σ_D a)/2 mod 2.",
    "progress_signal": "Both values of b for one D immediately reject a. A consistent full system gives explicit heights with N₂₈=0; no such solution is reported in the log."
  },
  {
    "idea": "Merge the ternary K₂,₄ lifts around one nine-type core: e₀ and the pairs eⱼ,e₀+eⱼ for j=1,…,4, each of cap q−1. At q=9, r=k=5, start with the ten weight-three and lexicographically first three weight-four Boolean singleton marks. At q=27 use 16 noncore Boolean marks of caps 2,…,2,1, or split the six leaf edges with caps (2,2,1) on five and (2,2,2) on one.",
    "why": "The lengths are 85 and 265 respectively. An all-tripled witness is impossible even after shifts g↦g+(q/3)W: after division, each leaf supplies at most q/3 terms and the central type at most q/3−1. The q=9 singleton variant is the cheapest first test and is not the logged split-edge construction.",
    "compute": "Start with untwisted heavies and the 243 singleton tag tables Wᵥ,ⱼ=aⱼvⱼ₊₁vⱼ₊₂ mod 3, indices cyclic. For each mark selection of length l and sum s, enumerate leaf totals Lⱼ in [0,2q−2] congruent to −sⱼ mod q. Set c=5q−l−ΣLⱼ. Completion is equivalent to 0≤c<q and [Σmax(0,Lⱼ−q+1), Σmin(q−1,Lⱼ)] containing −s₀−c mod q. For twisted heavies use x=D+3Y: tabulate heavy Y-sums mod q/3 by length with caps q/3−1, and match them against all bounded low digits D using the full shifted labels.",
    "progress_signal": "At q=9 only 8,192 mark masks and at most 16 leaf tuples per mask are needed per table. A completing mask rejects the table; exhaustive noncompletion certifies N₄₅=0, or N₁₃₅=0 in the larger lift."
  },
  {
    "idea": "Merge the q=8, r=6, k=7 row-shear and rotated-frame searches. Start with A=(000,011,101,110,111), support {0,1,2}² ∪ {3,4}² ∪ {(2,3)}, cap 7, and labels (Aᵢ,U(tᵢ)Aⱼ), where U(t)(x,y,z)=(x+ty,y+tz,z+t(x+ty)), t₀=0.",
    "why": "All 4,096 starting tables have N₈=0 by rowwise invertibility. The only 56-term profile divisible by four takes four from each cell and fails the row equations. The logged column reflections do not exhaust these row-dependent transformations.",
    "compute": "Tabulate each row's attainable right sums in C₈³ by length. Combine rows only at margins n of total 56 satisfying n≡λ(−1,1,1,1,−2) mod 8; these are all allowed margins. The same 512-state test covers the 1,024 cyclic-support shears and the independently oriented segment/triangle frames. In the frame variant, tabulate the unshifted sumset Hλ for each λ before translating row 1 by t.",
    "progress_signal": "One reachable zero rejects a table. For fixed frames, 0∈H₀ rejects every translation immediately; otherwise a shift with −λt absent from Hλ for all eight λ certifies N₅₆=0."
  },
  {
    "idea": "Search the q=8, r=6, k=7 five-cycle height family. Give cap 7 to 0, five singletons, five cycle edges and triples 012,123,234 in five Boolean coordinates. Only the eight edge/triple heights h in C₈ are free.",
    "why": "At length 98 the family has N₈=0. Taking four of each type fails because the projection degrees are (4,5,6,5,4). Unlike a generic 14-type search, the eight nontrivial counts uniquely determine every other count.",
    "compute": "Enumerate a∈{0,…,7}⁸. For projected degrees dᵢ, force singleton counts xᵢ=(−dᵢ mod 8); retain a precisely when the remaining origin count 56−Σa−Σxᵢ lies in [0,7]. Write h=b+4w. For each of the 4⁸ choices of b, every retained a with 4 dividing a·b imposes (a mod 2)·w=1+(a·b)/4 mod 2.",
    "progress_signal": "A contradictory subsystem discards b without testing its 256 lifts individually. A solution of all equations supplies an explicit h with N₅₆=0."
  },
  {
    "idea": "Break the known mixed-product margin certificate with odd bridge heights at q=16, r=k=6. Use A=(000,011,101,110,111), B=(0,e₁,e₂,e₃,(1,4,8)). Place seven 15s, four 11s and two 7s on {0,1,2}² ∪ {3,4}². On bridges 03,13,24,30,41 put caps 7,7,3,3,3 and add odd multiples of e₁ to the right labels, starting with +e₁ throughout.",
    "why": "This removes the specific witness that closed all 257,400 unshifted placements. Its first-block row and column totals are 73 and 70, forcing odd bridge traffic and hence a nonzero shifted right coordinate. Only 4,096 bridge count vectors are possible.",
    "compute": "For each bridge vector x enumerate full margins R,C of total 96 with ΣRᵢAᵢ=0 and ΣCⱼBⱼ=−e₁Σhₑxₑ mod 16. Subtract the bridge counts, check nonnegativity and block balance, then test integral capacitated flow separately on the 3×3 and 2×2 blocks.",
    "progress_signal": "Test x=0 first: a feasible flow rejects every bridge labeling on that cap placement. A failed balance or violated cut for every admissible case, not merely the old margins, certifies N₉₆=0."
  },
  {
    "idea": "Test the higher-rank binary Sidon lift at q=4, r=12, k=13. In F=F₂[z]/(z⁶+z+1) use coefficient-bit labels bₓ=(bits(x),bits(x³)). Give cap 3 to H={0,2,…,48} and cap 1 to L={1,3,…,25}. Set gₓ=bₓ+2(bits(λx⁵),bits(μx⁷)) for λ,μ∈F.",
    "why": "The length is 88. The Sidon property excludes four distinct low labels summing to zero, and two doubled distinct types cannot cancel mod 4, so N₄=0. An even 52-selection would require 26 heavy types but only 25 exist. All 4,096 lifts share the same subset tables.",
    "compute": "Tabulate Bₘ={XOR_Y bₓ:Y⊆H, |Y|=m}. Enumerate masks D⊆H∪L in the binary kernel XOR_D bₓ=0 with integral m=(52−|D|)/2 in [0,25]. Put c=(Σ_D bₓ)/2 mod 2 using ordinary coordinate sums. A mask completes exactly when c XOR (bits(λΣ_D x⁵),bits(μΣ_D x⁷)) belongs to Bₘ.",
    "progress_signal": "Test masks with both field power sums zero first: one hit eliminates all parameters. A surviving parameter pair after every kernel mask has been tested certifies N₅₂=0."
  },
  {
    "idea": "Lift the 18-cell q=16, r=k=6 grid by order-four shifts. On the A×A grid choose 11 heavy cells H of cap 15 and seven light cells of cap 3. Label each occupied cell g+4Wg with Wg∈C₄⁶.",
    "why": "This keeps length 186 but is outside the logged arbitrary +8W closure: even counts alone do not kill +4W. A cheap heavy-support test can eliminate a placement before searching any shifts or even choosing the light cells.",
    "compute": "Build Fₜ={ΣYg mod 4:ΣY=t, 0≤Y≤3 on H}. Reject H if 0∈F₂₄. Otherwise write X=P+4Y, with P independently in {0,1,2,3} on every occupied cell. For every P with integral t=(96−ΣP)/4 and ΣPg divisible coordinatewise by four, test whether −(ΣPg)/4−ΣP Wg belongs to Fₜ.",
    "progress_signal": "Retain only heavy supports that miss the quadrupled witness. For explicit shifts, nonmembership for every admissible P certifies N₉₆=0; a miss for P=0 alone does not."
  },
  {
    "idea": "Gate the q=25, r=k=6 simplex by a selector. At projections 0,e₁,…,e₄ put 24 lower copies of height zero each; add four upper copies of height one at 0 and 24 upper copies of height five at each eᵢ. These have selector zero. In selector one use first-five-coordinate labels 0,u,v,w with caps 24,24,24,2 and u,v,w independent mod 5.",
    "why": "At length 294 a witness needs exactly 25 or 50 selector-one terms: zero marks allow at most 125 terms by the projection margins. Neither permitted positive mark length can balance within the mark block alone. The very short w cap allows pairwise pruning before the more expensive triple search.",
    "compute": "Enumerate mark counts of total l=25 or 50 and sum (t,z) in projection and height. Choose nᵢ∈[0,48] congruent to −tᵢ mod 25, and require n₀=150−l−Σnᵢ in [0,28]. Test each origin upper count j∈[max(0,n₀−24),min(4,n₀)] with z+j divisible by five. Completion is equivalent to [Σmax(0,nᵢ−24),Σmin(24,nᵢ)] containing −(z+j)/5 mod 5.",
    "progress_signal": "First test profiles using no w: one success eliminates every extension of the pair u,v. Failure of the interval test for all profiles of a specified triple certifies N₁₅₀=0."
  },
  {
    "idea": "Split types inside the logged 18-cell q=16 grid instead of twisting each cell uniformly. Use its explicit nine-15, three-11, six-3 placement. Give cell (i,j) labels (Aᵢ,Aⱼ+4(wᵢⱼ+Uᵢⱼb)), with Uᵢⱼ invertible mod 4. Use the first five, four or one offsets b from A with caps (3,3,3,3,3), (3,3,3,2) or (3), respectively.",
    "why": "The length stays 186, but the logged even cell counts no longer specify a lifted witness. In particular four terms from one cell cannot reproduce four times its base label: their Boolean offsets would have to be identical, exceeding cap 3.",
    "compute": "For each occupied row compute the binomially weighted table Fᵢ(n,s) by length and right sum s∈C₁₆³. The occupied nonzero row labels 011,101,111 form a unimodular basis, so all four occupied row lengths must be multiples of 16. Convolve those layers at total length 96 and right sum zero.",
    "progress_signal": "Each row length has only 4,096 residue states. The resulting integer is the full indexed N₉₆ for the specified offsets; failure to lift the published profile is not the test."
  },
  {
    "idea": "Test the q=25, r=k=7 seven-link carry cycle. Link i has types eᵢ, −eᵢ+5tᵢeᵢ₊₁, eᵢ+(1+5hᵢ)eᵢ₊₁, with tᵢ,hᵢ∈{0,…,4}. Their caps are 24,Bᵢ,Lᵢ, where B₀=4 and otherwise Bᵢ=24, while L₃=3 and otherwise Lᵢ=4.",
    "why": "At length 343, every fivefold profile misses 175: division by five removes the marks and forces equal positive and negative counts on each axis, giving even length rather than 35. The carry space is large, but each fixed word has an exact test with only 25 boundary residues.",
    "compute": "For incoming residue u and local negative and mark counts b,m, force a=(b−m−u mod 25) in [0,24] and outgoing v=5tᵢb+(1+5hᵢ)m mod 25. Add binom(24,a)binom(Bᵢ,b)binom(Lᵢ,m)z^(a+b+m) to Fᵢ[u,v]. Extract [z^175]tr(F₀⋯F₆), truncating degrees above 175.",
    "progress_signal": "Cache local matrices by cap and carry pair. A positive coefficient rejects the word; a zero coefficient for an explicit word certifies absence of mixed selections as well as fivefold ones."
  }
]
