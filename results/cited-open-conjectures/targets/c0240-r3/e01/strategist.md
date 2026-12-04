[
  {
    "idea": "Search for a counterexample with small complement D = Z_n minus B, where several translates of D cover the same hole sets. Start with D = {1,3,4,5,9} modulo 11 and D = {1,3,4,9,10,12} modulo 13, then test every single-element replacement.",
    "why": "Writing H = Z_n minus S, two members are compatible exactly when H ∪ H' lies in a translate of D. If H lies in only one distinct translate, every other member's holes must lie there too, bounding the family by 2^|D|. Thus a strict counterexample can use only multiply covered hole sets.",
    "compute": "Enumerate subsets of the distinct translates of D and retain those covered at least twice. Join H and H' when some translate covers their union. Run an exact target-clique search for 33 vertices modulo 11 or 65 modulo 13.",
    "progress_signal": "A target clique gives the family by complementing its masks; record a covering shift for each pair. A completed no-clique result rules out that B for every family, not just a construction template."
  },
  {
    "idea": "Test whether combining parts of two canonical families can beat either one. This reduces to bipartite matching rather than general clique search.",
    "why": "Let L and R consist of sets containing B and B+s, respectively. All conflicts in L ∪ R run between the exclusive parts. Several sets added from R may therefore cost fewer sets from L than they contribute.",
    "compute": "For 13 ≤ n ≤ 16 and 7 ≤ n−|B| ≤ 9, test 32 inequivalent noninterval pairs (B,s) with distinct translates, prioritizing those where B ∪ (B+s) contains many other translates. Between L minus R and R minus L, put an edge exactly when the intersection contains no translate of B. Compute a maximum matching; each side has at most 511 vertices.",
    "progress_signal": "If the matching misses a right vertex, extract a Hall-deficient set X on the right. Keeping L minus N(X) and adding X gives an explicit family of size 2^(n−|B|) + |X| − |N(X)|. A perfect matching rules out every trade between those two families."
  },
  {
    "idea": "Look for a strict improvement on a noncanonical equality example by coupling the two seven-point fibres of Z_14 = Z_2 × Z_7.",
    "why": "Let A = Z_7 minus {0,1,3}. Requiring at least six points in the first fibre gives density 8/128 = 2^(−4) for B = {0} × A: two members miss at most two points there, and every pair lies in a shift of {0,1,3}. Adding a pattern in the second fibre lets a translate use either fibre for A.",
    "compute": "For each nonempty proper C ⊂ Z_7, take B = ({0} × A) ∪ ({1} × C). Enumerate the 12,870 upward-closed regions of the 8-by-8 grid of fibre counts. For profiles a,b the minimum intersection counts are r_i = max(0,a_i+b_i−7), and every mask of that profile is realizable. Scan the 16,384 masks once per B to tabulate which profiles always contain a translate. Test every pair of minimal profiles, including self-pairs.",
    "progress_signal": "A passing region P wins exactly when the sum of binom(7,a_0)·binom(7,a_1) over a in P exceeds 2^(14−|B|). Its minimal profiles and C specify the family completely. Recovering equality for C empty is an exact control, not a counterexample."
  }
]
