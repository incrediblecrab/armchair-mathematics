[
  {
    "idea": "Extend deficit-three profiles at N=4t²−1 by one weight, searching beyond the known square-family profile.",
    "why": "For a reflection-symmetric profile G on this odd grid, the even centered moments vanish automatically. Deficit three therefore costs just one equation: A=Σ_{k<N/2}(−1)^k C(N,k)(N−2k)G(k)=0. At a=2t²−t−1 the terms for a and a+1 cancel exactly, giving a positive control. The extension to n=N+1 need not be reflection-symmetric.",
    "compute": "Take 61≤t≤80, skipping prime n+1. For u=0,…,7 put b=a−ut and split [b,b+t−1] into {b}, {b+1}, {b+2}, and [b+3,b+t−1]. Select any of these 32 cells, reflect the selection about N/2, and set G=0 elsewhere. Each cell contributes additively to A and to E=q_G(N+1)=Σ_{k=0}^N(−1)^(N−k)C(N+1,k)G(k). Split the cells 16+16 and match subset sums to (A,E)=(0,0) or (0,1), first modulo 2^61−1 and then over the integers.",
    "progress_signal": "Recover the known seed as an exact A=0 control. A nonempty match with exact E∈{0,1} specifies the counterexample: append E and report its selected cells, t, and four integer moments. A miss excludes all 2^32 selections at that t, not all extensions."
  },
  {
    "idea": "At n=33554, assemble a profile from two overlapping windows whose highest finite differences vanish by an explicit binomial identity.",
    "why": "With N=n−3=33551 and a=12814, C(N,a)+C(N,a+1)=C(N,a+2): after clearing denominators this is 20737·20736=12816·33552. Thus a length-(N+1) window can have zero Nth difference without being a palindrome. Four such windows, starting at 0,1,2,3, are necessary and sufficient for deficit at least four.",
    "compute": "For starts s=0 and 3 prescribe d_s(k)=(−1)^k[F(s+k)−F(s+N−k)] for k<N/2. Allow d_s∈{−1,0,1} on [a−11,a+12] and zero elsewhere. Enumerate all exact relations Σ C(N,k)d_s(k)=0 by matching two lists of 3^12 signed sums modulo 2^61−1 and checking integer survivors. For each pair of relations, impose their bit differences on F. There are at most six free component bits: composing the two window reflections links x to x+6 wherever both indices exist. Test the windows at starts 1 and 2 on every consistent assignment.",
    "progress_signal": "The displayed triple and its negative must appear in the relation list. Record how many nonconstant assignments also pass the third window. Passing the fourth yields an explicit F; certify it independently with m_0=m_1=m_2=m_3=0 over the integers."
  },
  {
    "idea": "Search dense profiles defined by two binary parity checks on the bits of the Hamming weight, at n=32767 and 65535.",
    "why": "For n=2^m−1, reflection complements every bit of k. If both check masks have even Hamming weight, each of their four fibers is reflection-invariant, so two centered moments vanish identically. These fibers can depend on the highest bit and occupy exactly one quarter of the grid; they are not short-period masks with a few edits.",
    "compute": "Take distinct nonzero m-bit masks a,b of Hamming weight at most four, with at least one using the highest bit. Test F(k)=1[a·k=u and b·k=v] for all four binary targets, with dot products modulo two. For j=0,1,2,3 compute the Walsh transform W_j of (−1)^k C(n,k)(n−2k)^j modulo 1000000007. Since W_j(0)=0, four times the fiber moment is (−1)^u W_j(a)+(−1)^v W_j(b)+(−1)^(u+v) W_j(a XOR b). Four transforms per size serve every mask pair.",
    "progress_signal": "Count survivors after the symmetry-forced rows and after the remaining rows separately. For any four-row modular survivor, report (n,a,b,u,v) only if direct integer summation gives all four ordinary moments zero; a modular match alone is not a counterexample."
  }
]
