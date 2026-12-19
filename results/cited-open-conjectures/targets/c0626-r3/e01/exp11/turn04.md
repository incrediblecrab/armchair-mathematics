REPORT:
**The repeated-Fano-packet hypothesis is ruled out for every proposed \(q=2\cdot4^a\ge8\).** Every sequence in the family has a zero-sum subsequence of length \(3q\). This is consistent with the conjecture, but does not prove it for other sequences.

At \(q=8\), the exhaustive search found a 24-term zero sum for every choice of \(h\), both label maps, and all tail capacities. For \(h=0,1,\ldots,5\), the minimum numbers of matching packet-side `(size, residue)` pairs were respectively **2, 1, 2, 2, 2, 2**.

A second finite computation rules out larger \(q\). Write \(L=q/8\) and \(f=\lfloor h/L\rfloor\). Group identical packets and identical tail labels into batches of \(L\), discarding remainders. There are at least four packet batches, since \(\lfloor r/L\rfloor=5\) and the two packet types lose at most one batch to separate rounding. Also,
\[
f+\sum_{j=0}^3\lfloor t_j/L\rfloor\ge 16-4=12,
\]
since \(h+\sum_jt_j=16L\). Thus the reduced instance contains \(f\) full packets, \(p=\max(0,4-f)\) punctured packets, and \(12-f\) tail terms.

| Full \(f\) | Punctured \(p\) | Tail terms | Profile pairs tested | Missing length 24 | Missing both 8 and 24 |
|---:|---:|---:|---:|---:|---:|
| 0 | 4 | 12 | 6,336 | 24 | 0 |
| 1 | 3 | 11 | 414,720 | 390 | 0 |
| 2 | 2 | 10 | 368,400 | 64 | 0 |
| 3 | 1 | 9 | 352,512 | 150 | 0 |
| 4 | 0 | 8 | 3,000 | 32 | 0 |
| 5 | 0 | 7 | 2,880 | 0 | 0 |

The exact test used vectors \(1,\ldots,7\) in binary, omitting 7 for a punctured packet. For every label map into \(\{0,1,2,3\}\), it enumerated the zero-XOR subsets and recorded each pair `(size, label sum mod 8)`. Adding these pairs across packets and matching against bounded tail choices tests subsequence existence exactly. Duplicate profiles can be merged, and a profile containing another can be discarded: every witness for the smaller profile remains available in the larger.

**Why length 8 suffices:** repeating a reduced witness across its \(L\) copies gives an actual zero sum of length \(q\) or \(3q\). If it has length \(q\), set it aside. By the abelian \(2\)-group Davenport formula, \(D(G\oplus C_q)=4q-2\). Tagging each term with \(1\in C_q\) therefore finds a zero sum of length \(q,2q\), or \(3q\) among any \(4q-2\) remaining terms. A \(2q\)-sum completes the saved \(q\)-sum; a \(3q\)-sum finishes directly. If a second \(q\)-sum is found, exactly \(4q-2\) terms remain, and one more application finishes in all three cases. Thus none of the 660 reduced profile pairs missing length 24 yields a counterexample.
