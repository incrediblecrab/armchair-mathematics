[
  {
    "idea": "At k=8, partially square the 50-vertex Hoffman–Singleton graph H. Choose a set S of vertices and make each original neighborhood N_H(s), s in S, a clique. Do all additions simultaneously.",
    "why": "The log favors the conjecture, but H starts with a cop to spare: its degree seven and girth five give c(H) >= 7, whereas six suffice for a violation. Every nonedge of H has a unique common neighbor, so choosing a vertex adds a precisely identifiable set of chords. The question is whether these destroy all induced P8s before five cops can win.",
    "compute": "For each conjugacy class of fixed-point-free order-five automorphisms of H, enumerate the 1,024 unions of its ten cycles as S. Then test single-vertex flips modulo the stabilizer of S. On each resulting graph, search globally for an induced P8 and for a dominating five-set. Run the exact five-cop fixed point on survivors, allowing passes and repeated positions.",
    "progress_signal": "A P8-free completion with a nonempty four-cop fixed point would already retain a certified lower bound of five. Count it as a counterexample only with explicit S and a nonempty final robber row for every five-cop multiset."
  },
  {
    "idea": "At k=8, test eight-sheeted covers of K7 with pair-specific matchings. Vertices are (i,x), with i in {0,...,6} and x in F2^3; join (i,x) to (j,x+a_ij) for i != j, where a_ij=a_ji.",
    "why": "The robber has six exits in distinct fibers, and the matching used to follow an exit depends on both fibers, unlike the logged common-label construction. Every three fibers induce only triangles or six-cycles: going around a base triangle twice cancels its gain. Thus three fibers alone cannot produce a P8.",
    "compute": "Normalize a_0j=0 by relabeling fibers. First classify the five-fiber restrictions: their six free gains define a map F2^6 -> F2^3, giving only 2,110 kernels up to change of sheet coordinates. Test each restriction globally for P8, including disconnected restrictions. Extend surviving tables to six and seven fibers, pruning any forbidden five-fiber restriction. On 56-vertex survivors require gain rank three for connectivity, then run the five-cop fixed point.",
    "progress_signal": "If every five-fiber table of rank at least two contains a P8, the whole family is excluded: two independent normalized gains and fiber 0 involve at most five fibers. Otherwise a surviving rank-three seven-fiber table is an explicit host; retain its gains and final row masks, not merely its six exits."
  },
  {
    "idea": "At k=8, exhaust nonabelian Cayley graphs on A5 whose connection set T is inverse-closed and invariant under conjugation by (123), but need not be a union of full conjugacy classes. Join g to gt for t in T.",
    "why": "These graphs have no prescribed cells or private centers. Left translation instead makes one exact escape test at the identity informative everywhere: if five vertices other than the identity cannot cover its closed neighborhood, every safe robber position has a safe reply after every cop move.",
    "compute": "Exclude the identity from T. Inversion gives 37 parts on the 59 nonidentity elements; conjugation by (123) fixes one part and cycles the rest in threes, leaving 13 binary choices. Screen all 8,192 masks for generation of A5 and for an induced P8 starting at the identity; by translation this path test is global. On survivors test domination and the identity escape condition. If the escape condition fails but domination does not settle the game, compute the exact five-cop fixed point modulo left translation, translating robber positions along with the cop multiset.",
    "progress_signal": "A P8-free generating mask with escape-cover size at least six certifies that the initial safe rows are already fixed; report T and their minimum size. A smaller escape-cover size is not a rejection: only an empty final row rules out that mask."
  }
]
