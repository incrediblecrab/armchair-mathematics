[
  {
    "idea": "At (11,4), look for a seven-coordinate restriction with negative ballot defect, then try to extend it across four coordinates.",
    "why": "For every fixed seven-set J, averaging the paper's inequality (1) over orderings gives sum_U δ7(F_{J,U}) ≤ 330−|F|. Thus every counterexample needs a negative-defect fiber over every J. This is a necessary filter, not an assumed template.",
    "compute": "For a seven-point antichain A, let h_j count its shattered j-sets. Run two exact 128-member Boolean models seeking D=105h_0+90h_1+70h_2+42h_3−105|A|<0. Normalize a missing trace on {1,2,3} to either the empty set or {1}: if all triples were shattered, D≥0 by Sperner, and relabeling and complementation cover all missing-trace types. For a negative root, try a lift with five fibers A_t indexed by the weight t of the four outside bits. For t<u forbid X⊆Y with X in A_t and Y in A_u. Require sum_t C(4,t)|A_t|≥331. On a five-probe using q outside bits, a trace with j outside ones occurs exactly when some A_t with j≤t≤j+4−q realizes its core trace.",
    "progress_signal": "Certified infeasibility of both local models would settle d=4 for every n≥8. A negative fiber alone is only a search root; a successful lift must give the five fiber lists, their weighted size, and a missing trace on every five-probe."
  },
  {
    "idea": "At (11,4), search for a wide antichain inside a class with one prescribed alternating trace missing on every five-set.",
    "why": "This reverses the failed size-first searches: the VC bound holds before any members are selected. Coordinating the missing traces by a common priority order allows their forbidden subcubes to overlap. Flipping coordinates then changes containment without losing any VC certificate.",
    "compute": "Try three priority orders on [11]: increasing, odds then evens, and 1,11,2,10,3,9,4,8,5,7,6. On each five-set S in numerical order, forbid the unique alternating bit pattern T(S) having a 1 at the last-priority element of S. Enumerate the masks avoiding all 462 forbidden patterns. For each coordinate-flip mask R not containing 11, XOR every surviving mask with R and compute its exact width by bipartite matching on strict inclusion. These 1,024 flips per order suffice because global complementation preserves width; each matching has at most 562 vertices per side by Sauer–Shelah.",
    "progress_signal": "Width at least 331 yields an explicit maximum antichain, with missing trace T(S) XOR (R intersect S) on each S. Otherwise the largest width and its matching-derived chain cover measure the exact deficit for these classes."
  },
  {
    "idea": "At (15,6), use the edges of K6 as coordinates and mix seven-edge and eight-edge graph isomorphism types.",
    "why": "Both interior ranks are present, but membership can distinguish graphs with the same edge count and degree sequence. The same incidence structure also reduces all seven-edge VC probes to just 24 types, so asymmetric traces within each probe can be checked exactly.",
    "compute": "Enumerate the 24 unlabeled types at each rank. Select one to three eight-edge types, retain all seven-edge types contained in no selected eight-edge graph, then omit up to two more seven-edge types to kill traces. This gives at most 699,524 candidates. Count labeled members by orbit size and discard totals below 5,006. For each surviving candidate and each representative seven-edge probe S, OR the precomputed 128-bit trace masks of its retained types; a type's mask must use all labeled copies, not just its representative.",
    "progress_signal": "Minimize the number of shattered probe types among candidates of size at least 5,006. Zero certifies a counterexample via the retained graph types, their orbit sizes, and one missing trace per probe type. A positive minimum excludes only this finite search class."
  }
]
