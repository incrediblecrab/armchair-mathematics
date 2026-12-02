[
  {
    "idea": "At (k,ℓ)=(4,7), try deleting unevenly spaced vertices from a circle so that 21 survive but no blue ordered AP₇ survives.",
    "why": "Take 4q−1 sites and colour an edge red exactly when both circular arcs between its endpoints have length at least q. A red MC₄ would require four clockwise gaps summing to at least 4q, so it is impossible. Deleting sites preserves this guarantee but breaks periodicity in the surviving vertex ranks. The deletion pattern can therefore target blue paths near the cut defining the linear order.",
    "compute": "For q=6,7,8, use one Boolean variable per site in the fixed order 0,...,4q−2 and require exactly 21 selected. Enumerate the 7-subsets of the ambient circle in sorted order; whenever ranks 1,7,2,6,3,5,4 form a blue path, forbid selecting all seven sites. The largest instance has only 31 selection variables.",
    "progress_signal": "A satisfying site list gives an explicit colouring at C=21. Independently enumerate its 4- and 7-subsets and report both target counts. Checked UNSAT for all three q values excludes precisely these three host sizes."
  },
  {
    "idea": "At (7,5), look for a 26-vertex counterexample whose longest increasing red path has exactly seven vertices.",
    "why": "If h(v) is the longest red path ending at v, each height class is a blue clique and has size at most four. Thus seven is the minimum possible maximum height at N=26. For a vertex v, let t(v) be the longest nonincreasing subsequence of heights ending there. Such a subsequence is also a blue clique. The pairs (h,t) therefore occupy distinct cells of a 7×4 grid with just two holes, and the vertex order respects coordinatewise order. A red MC₇ must visit all seven heights in succession and close from height 1 to 7.",
    "compute": "Try three grid orders, sorting cells by (ah+t,h) for a=1,2,4. In one SAT instance per order, let the solver choose the two holes. Force edges not increasing in height blue. Only rising edges between successive heights or from 1 to 7 need colour variables: every other rising edge can safely be red because it can serve neither on the seven-height chain nor as its closing edge. Forbid a red closing edge whenever its endpoints are joined by a red chain through all seven retained heights, and forbid blue AP₅ on retained tuples in rank order 1,5,2,4,3.",
    "progress_signal": "A model gives the holes and all non-forced edge colours at C=26; verify zero targets by direct subset enumeration. Three checked refutations would exclude those grid orders, not all height-seven colourings."
  },
  {
    "idea": "Test for a downward failure at (8,4): does every colouring on 22 vertices already force a target, one vertex below C=23?",
    "why": "Blue AP₄ avoidance has an exact local characterization. Every blue edge bd, b<d, must either go to b's first blue neighbour on its right or come from d's leftmost blue neighbour. Failure of both conditions supplies a<b<c<d with ad, bd and bc blue, exactly the required path a,d,b,c. This makes an unrestricted upper-bound test possible without assuming any block structure or symmetry.",
    "compute": "Give each blue edge at least one of those two roles. The first role forces bc red for every b<c<d; the second forces ad red for every a<b. For each increasing 8-tuple require at least one blue edge among its seven consecutive edges and its closing edge. Run proof-logging SAT on N=22 and independently regenerate the clauses and check any refutation.",
    "progress_signal": "A checked UNSAT proof certifies R_ord(MC₈,AP₄)≤22<23 and disproves the conjecture. A SAT model with both target counts verified zero instead proves R_ord≥23 and rules out a downward failure at this pair."
  }
]
