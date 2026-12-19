[
  {
    "idea": "At (ν,k)=(20,5), look for two overlapping low-codegree witnesses of different shapes: a K₃,₇ missing one edge and a K₅,₅ missing another in H=G̅.",
    "why": "In the first cut, the two unaffected vertices p,q on the three-side have exactly the seven-side B as their H-neighborhood. Thus every vertex v outside the cut with |N_H(v)∩B|≤1 creates another edge pv of G that needs a large-cut witness. Testing whether a 5+5 cut can supply it targets coexistence, rather than planting one indispensable edge and hoping the others follow.",
    "compute": "Fix the first cut and such a v. Enumerate placements of the second cut rooted at pv modulo permutations preserving the first, rejecting degree above seven or codegree above one at either root. For each surviving placement, use bounded SAT runs to fill the unspecified edges. On a failed ten-set S, require either that a specific perfect matching on Sᶜ be broken or that S acquire a perfect matching. Do not require all ten-sets to be matchable.",
    "progress_signal": "Count feasible overlaps, then count witnessed edges only in completions passing complementary positivity. A hit requires the labeled graph and, for every edge xy, a ten-set S containing it with P(S)=P(S−{x,y})>0 and P(Sᶜ)>0. UNSAT excludes only the specified overlap."
  },
  {
    "idea": "At strict order (26,8), search for an irregular complement that is saturated for the ten-vertex Tutte obstructions.",
    "why": "If Δ(H)≤7, every induced 16-set in G has minimum degree at least eight and hence a perfect matching. Unlike at order 20, minimality is therefore exactly a local saturation test: H must avoid every ten-set obstruction, but adding any missing edge must create one.",
    "compute": "Use two copies of ℤ₁₃. Specify H by two internal symmetric offset sets of different sizes and one arbitrary cross-offset set; the unequal degrees exclude Cayley graphs. Enumerate under the degree cap, quotienting by relative translation, common scaling and layer exchange. For u=0,…,4, form all complete multipartite patterns whose u+2 odd part sizes sum to 10−u. Test by bitsets that H contains none and that every H+xy contains one. Keep patterns requiring degree eight in the addition test. The omitted u vertices pad a pattern to a bad ten-set.",
    "progress_signal": "Report the fewest additions that still avoid all patterns among obstruction-free representatives. Zero gives an explicit offset certificate: output a pattern embedding for each missing-edge orbit and a perfect matching on the complementary 16 vertices."
  },
  {
    "idea": "At (20,5), search unions of twelve round-robin one-factors, using the factors themselves to find deletion witnesses.",
    "why": "The union has forbidden degree 12 without requiring vertex transitivity. For an edge e in a selected factor F, five pairs of F can supply a residual ten-set containing e while the other five pairs already certify its complement. The only remaining witness question is whether every perfect matching of those ten vertices uses e.",
    "compute": "On {∞}∪ℤ₁₉ take F_a={∞a}∪{{a+i,a−i}:1≤i≤9}. Enumerate the 50,388 twelve-label choices modulo affine relabeling. For each e, first try the 126 five-pair selections in its factor containing e, checking P(S)=P(S−V(e)). If that shortcut misses e, scan unrestricted ten-sets before declaring it removable. Check complementary positivity for every ten-set of each prospective hit.",
    "progress_signal": "Record separately how many edges have factor-supported witnesses and how many have unrestricted witnesses in an extendable union. Only 120/120 in the latter count is a counterexample; the twelve labels and one count triple per edge make it reproducible."
  }
]
