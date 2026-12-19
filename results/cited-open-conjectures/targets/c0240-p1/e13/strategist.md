[
  {
    "idea": "Resolve the entire seven-overlap branch at d=11 by searching only moduli 17 and 19.",
    "why": "Let T consist of zero and the fourteen shifts with r_s=7, assuming all other nonzero overlaps are smaller. For x,y in T, the sets D∩(D+x) and D∩(D+y) share at least 7+7−11=3 points, so r_(x−y)≥3. Only six units of overlap remain per inverse-pair ledger, hence |T−T|≤19. Kneser's theorem gives its stabilizer order at least 30−19=11. Since |T−T| is a multiple of that order and contains zero, T−T is itself a subgroup K of order 15, 17, or 19. Splitting D across K-cosets would create at least 10 unordered cross-coset pairs, but only six remain. Thus D lies in one coset; order 15 is impossible since 7·7<55.",
    "compute": "Enumerate 11-subsets at orders 17 and 19, retaining inverse-pair overlap profiles (7,7,7,7,7,7,7,6) and (7,7,7,7,7,7,7,3,3), respectively. Quotient by affine equivalence. For each survivor, group distinct holes H by P(H)={t:H⊆D+t} and solve the weighted intersecting-mask clique problem with target 2049.",
    "progress_signal": "A clique of weight at least 2049 gives explicit holes whose complements are the requested family. Exact upper bounds of 2048 for all survivors close this branch at every odd modulus, not just through a numerical cutoff."
  },
  {
    "idea": "Look for a Hall deficit between two translates of an 11-point block made of two separated runs.",
    "why": "This tests every family covered by the two translates, not just a prescribed trade. For blocks D and D+s, let L and R be the holes belonging exclusively to the first and second block, respectively. Both sides have size m=2048−2^{r_s}. Join H in L to J in R exactly when P(H)∩P(J) is empty. All common holes can be included freely. By bipartite matching duality, the exact optimum inside this cover is 2048+m−ν, where ν is the maximum matching size. A deficit of just one suffices.",
    "compute": "For n=23,29 take D={0,…,a−1}∪{a+g,…,10+g}, with 1≤a≤5 and 1≤g≤(n−11)/2. These blocks have r_1=9. Test 1≤s≤(n−1)/2; merge identical placement masks on each side and use their multiplicities as integer flow capacities.",
    "progress_signal": "If ν<m, output a deficient set X⊆L: X, all of R outside its neighborhood, and all common holes form a directly checkable witness of size 2048+|X|−|N(X)|. A perfect matching excludes every family under that two-block cover, but not families requiring three blocks."
  },
  {
    "idea": "Test a four-point pattern that requires different pair distances in adjacent fibers: in Z₃×Z₅≅Z₁₅ take B={(0,0),(0,1),(1,c),(1,c+2)} for c=0,…,4.",
    "why": "Each five-point fiber must serve both as the distance-one row of one placement and the distance-two row of another. Those two distance graphs together form K₅, so no common labeling by the three nonzero two-bit vectors makes every required pair independent. This obstructs the simplest row-wise product proof without ruling out a global four-bit certificate or implying a counterexample.",
    "compute": "For each c, enumerate the 32³ triples of row masks S. Record Q(S)={(i,h):h and h+1 belong to row i, and h+c and h+c+2 belong to row i+1}, with cyclic indices. Group by Q and seek pairwise-intersecting nonempty masks of total weight 2049. A cheap exact exclusion test first is to assign four-bit columns to the 15 positions, fixing B as a basis and requiring every translated B to be a basis.",
    "progress_signal": "Selected masks of weight at least 2049 expand to explicit sets; a shared (i,h) certifies the required translate for each pair, including self-pairs. A global basis assignment proves the 2048 upper bound for that c. Failure to find an assignment is not positive evidence."
  }
]
