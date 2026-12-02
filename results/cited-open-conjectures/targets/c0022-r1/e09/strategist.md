[
  {
    "idea": "Look for the unresolved diameter-11 winner through its quotient: a distance-regular graph of valency 33, diameter 5 and odd girth 11 with least eigenvalue −t near −13.",
    "why": "Its bipartite double has θ₁=t. At t=13 the same index already beats both endpoints: u₁=13/33, u₂=17/132, and reflection gives D(9,10)=1/33 and D(9,11)=305/12. The small first margin makes exact arithmetic essential.",
    "compute": "Use a quotient-specific bound before enumerating. In the last layer about x, each vertex has c₅ possible first neighbors on a geodesic from x. Vertices sharing such a neighbor form an independent set, since an edge would give an odd closed walk of length 9. The last layer is (33−c₅)-regular with least eigenvalue at least −t, so Hoffman's bound gives c₅/33 ≤ t/(33−c₅+t), hence c₅≤t. The log's quadratic forces t<14, leaving only 1,820 nondecreasing tuples 1≤c₂≤⋯≤c₅≤13. Form the six-layer quotient matrix with a₀=⋯=a₄=0 and a₅=33−c₅. Isolate its least root, then check both signs, layer sizes, intersection numbers and multiplicities exactly.",
    "progress_signal": "No surviving tuple closes the entire (11,33,9) case, including irrational t. A surviving tuple is only a realization target: require an explicit quotient and verify its layers before claiming its double."
  },
  {
    "idea": "Test partial-flag graphs of the twisted building of ²E₆(q), starting with q=2,3.",
    "why": "Unlike the split hexagon chamber graphs, this building has relative rank four and two panel thickness parameters, q and q². A partial-flag move can therefore have different numbers of continuations in early and late layers. The flags are actual vertices, so a winning computation would not leave an array-realization problem.",
    "compute": "In W(F₄), take each standard parabolic W_J omitting one or two nodes. On G/P_J use adjacency given by a nonidentity double coset W_J w W_J together with its inverse, taking minimal representatives of length at most three. Compute integer neighbor counts in the unequal-parameter parabolic Hecke algebra, normalized per target flag rather than per chamber. BFS on double cosets; reject disconnected cases and any layer whose orbitals disagree on their backward, same-layer or forward counts. W(F₄) has only 1,152 elements.",
    "progress_signal": "For each survivor of diameter at least five, isolate the second-largest layer root and test both endpoint signs at every eligible i. A win is reproducible from (q,J,w,i), the intersection array and the two exact signs; a loss excludes that move without enumerating the building."
  },
  {
    "idea": "Search Lee-metric coset graphs of quaternary cyclic codes whose binary Gray images are nonlinear, rather than taking more binary Golay minors.",
    "why": "The Gray map preserves Lee distance but need not turn a quaternary code into a binary linear code. These quotients can therefore have different farthest layers from binary syndrome graphs, while translation still makes a one-root distance-regularity check conclusive.",
    "compute": "For n=15,21 enumerate ideals C of Z₄[x]/(xⁿ−1) of index at most 65,536. Since n is odd, each lifted irreducible factor admits just three component ideals: zero, (2), or the whole component. Keep nonlinear Gray images and require all 2n images of ±e_j to be distinct and nonzero. BFS the quotient with those steps. As a cheap exact rejection, its number of distinct eigenvalues, obtained from 2n−2w for the Lee weights w of C⊥, must equal the BFS diameter plus one. Check neighbor-count constancy at every quotient element for survivors.",
    "progress_signal": "For a distance-regular survivor, the smallest positive dual Lee weight gives θ₁ exactly. Return the component ideals, intersection array and one index with both D signs strictly positive; if none wins, the specified code range is exhausted rather than merely sampled."
  }
]
