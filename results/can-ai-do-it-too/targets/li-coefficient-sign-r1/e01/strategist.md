[
  {
    "idea": "A cherry next to a degree-3 fork gives a counterexample to 4.9. Take the path 1–2–…–20, attach two leaves to vertex 9 and one leaf to vertex 10. This 23-vertex tree has maximum degree 4 and [e_(3,2^10)]X_T = 5.",
    "why": "In any partition without singleton blocks, each added leaf stays with its neighbor. The tree therefore reduces exactly to a path with vertex weights (1^8,3,2,1^10). Only three prefix sums are forbidden as block boundaries: 9, 10 and 12.",
    "compute": "Let P={0,…,23} minus {9,10,12}. Set D[0]={()}; for each positive j in P, let D[j] contain sort(q appended with j-i) for every i in P with i≤j-2 and q in D[i]. This gives |D[23]|=253=p(23)-p(22), certifying every singleton-free type. Types with singletons follow by merging the 1s into one block and then peeling leaves from that block. For the coefficient, use the same boundaries with F[0]=1 and F[j]=sum over i<j in P of F[i]w(j-i), modulo z², where w(1)=0, w(d)=-2 for even d, and w(d)=dz for odd d≥3. Theorem 4.1 gives this weight because k=10 is even: each even block contributes -2 and the unique odd block contributes its size. The recurrence gives F[23]=5z.",
    "progress_signal": "The full type count and the positive coefficient certify that 4.9 is false. This tree does not refute 4.6: vertex 9 has two leaf neighbors."
  },
  {
    "idea": "For 4.6, search only four-legged spiders S(1,a,b,c) with 2≤a≤b≤c. Start with 22≤n=2+a+b+c≤45 and c≥floor(n/2).",
    "why": "This loses no counterexample order. At a degree-4 vertex of a counterexample, Theorem 4.5 forces exactly one leaf neighbor. Straighten each of the four branches into a path of the same order: every connected-partition witness survives by laying its noncentral blocks from each tip inward and leaving the remainder at the center. The bound on c is necessary for the most balanced two-block type.",
    "compute": "For each singleton-free type, put a largest part at the center and pack all remaining parts into bins of capacities a,b,c. This is exact: if a larger part was on a leg, swapping it with the central part only frees space on that leg. Use a Boolean DP on the first two bin loads; the processed total determines the third. Test types with one or two consecutive part sizes first, then all remaining types on survivors.",
    "progress_signal": "A surviving triple plus one bin assignment per singleton-free type certifies a counterexample to 4.6. Conversely, one failed type per triple excludes every tree in the tested order range, not just spiders."
  },
  {
    "idea": "Test whether 4.9 also fails outside caterpillars by forking both long legs of S(6m,6m-2,1,1). Keep its two leaves; replace each long leg of size M by a path of d edges to a fork with terminal paths of lengths b,c, where d+b+c=M, d,b are odd and at least 3, and c is even and at least 2.",
    "why": "Straightening the two forks recovers a known CPET spider, so the necessary branch-size test at the degree-4 vertex is already satisfied. Unlike the 23-vertex example, both sides now branch even after the leaves are removed.",
    "compute": "Enumerate m=2,3, starting at m=3 with (d,b,c)=(3,3,12) and (7,3,6). Reject missing two-block types first. On survivors, root at the degree-4 vertex and count states (open component size, sorted closed component sizes): keeping a child edge merges the open sizes; cutting it closes the child's open component. Close the root last. The resulting type counts certify CPET directly and give the coefficient by Theorem 4.1.",
    "progress_signal": "The specified 37-vertex seed has coefficient +7 and realizes every two-block type: terminal paths give smaller sides 1 through 12, and the two fork stems give 10 through 18. Full type coverage, not these two screens alone, would certify a noncaterpillar counterexample."
  }
]
