REPORT:

**No counterexample exists in the proposed seven-window family.** For \(4\le n\le50\), the exact search found 3,564 normalized tuples passing the displacement test, 18 ties, and no strict win. A finite reduction rules out a win at larger \(n\) too. This settles the tested hypothesis, not the general conjecture.

**Exact equality certificate.** Take \(G=\mathbb Z/7\), \(C=\{0,1,3\}\), \(B=\{2,4,5,6\}\), \(D=\{0\}\), and \(d=1\). Then \(T=C\) and \(T-T=G\): the positive differences are \(1,2,3\), and their negatives supply the other nonzero residues. Thus every pair of omitted singletons lies in a translate of \(C\), so the corresponding intersection contains a translate of \(B\). The omission family consists of the empty set and seven singletons. Its density is exactly \(8/128=1/16=2^{-|B|}\), not greater.

**Why the finite search suffices.** Write \(r=|C|-|D|\), and take \(C\) to have two runs. For \(r=1\), there are at most two placements in \(T\): a one-run \(D\) has at most one start per run of \(C\); a two-run \(D\) must occupy both runs, with one run fitting exactly in each assignment. Thus \(|T-T|\le3\), and a passing step produces at most three distinct windows. If there are three, writing \(s=|D|\), each pair intersects in exactly \(s-1\) points because its union fits in a translate of \(C\). Inclusion–exclusion gives \(N\le3\cdot2^s-2\cdot2^{s-1}=2^{|C|}\).

For \(r=2\), a strict win needs at least five distinct windows by the union bound. Except possibly at \(n=6\), \(T\) is covered by two pairs of consecutive residues:

- A one-run \(D\) has at most two adjacent starts per run of \(C\). If the two runs of \(D\) occupy different runs of \(C\), each assignment likewise has at most two adjacent starts: one run has at most one point of slack.
- If both runs of \(D\) fit in one run of \(C\), the two unused points must be the singleton other run of \(C\) and a one-point gap inside the occupied run. This fixes that placement. Two *additional* placements would require either run of \(D\) to fit on the singleton, so \(D\) consists of two points at distance two. Both neighbors at distance two from the singleton of \(C\) must then lie in its three-point run, forcing both intervening gaps to have length one and \(n=6\).

Consequently \(T-T\) lies in three arcs of length three. It must contain \(\{-6d,\ldots,6d\}\), so a passing step of order \(m\ge5\) has \(m\le9\). Also \(\gcd(n,d)\le2\): otherwise each arc contains at most one multiple of that gcd. Hence \(n=m\gcd(n,d)\le18\), which also covers the exception.

In that finite range, every passing slack-two tuple with at least five distinct windows normalized to \(C=\{0,2,3\}\), \(D=\{0\}\). The exact counts were **\(6/8,\ 7/8,\ 8/8\)** of the benchmark at \(n=5,6,7\), respectively. Seven distinct windows attained equality only.
