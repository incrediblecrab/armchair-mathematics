REPORT:

**The alternating-guard switch is strictly smaller than the fixed-ear star for every \(k\ge1\).** Even after retaining every star member compatible with the outsiders, this construction gives no counterexample. It does not settle Kalai’s conjecture for other families.

I enumerated triangulations as sets of interior chords for \(k=1,2,3,4\). For each star member, I checked which outsiders shared an actual chord with it and counted it as lost exactly once if it missed any outsider. The outsiders were pairwise intersecting, with no chord common to all of them.

| \(k\) | \(n\) | Star size | Outsiders | Distinct star loss | Completed size | Gain |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 9 | 132 | 33 | 122 | 43 | −89 |
| 2 | 11 | 1,430 | 98 | 1,186 | 342 | −1,088 |
| 3 | 13 | 16,796 | 306 | 10,956 | 6,146 | −10,650 |
| 4 | 15 | 208,012 | 990 | 102,234 | 106,768 | −101,244 |

**All-\(k\) sign certificate.** A star member that misses every prescribed chord of a packet has a disjoint filling of that packet: in each face, complete its chords lying inside the face to a triangulation, then rotate that triangulation by one face vertex. Each diagonal crosses its own rotation, so the rotated filling shares none of those chords. Consequently, a star member missing \(P\) would need both \(a\) and \(b\) to meet every filling of the first two packets: it cannot use \(p\) or \(q\), since both cross the star ear. But \(a\) and \(b\) cross. Thus **every star member missing \(P\) is lost**, regardless of the third packet.

Writing \(D\) for distinct loss and \(M=2k+4\), the paper’s Lemma 4 applied to the \(k\) noncrossing ears \(P\) says that avoiding all of them is at least as frequent as containing all of them. Deleting their tips in the latter case gives
\[
D\ \ge\ A(M,k)\ \ge\ C_{M-k}
 = C_{k+4}\ \ge\ 3C_{k+3}
 \ >\ 2C_{k+3}+C_{k+2}=|X|.
\]
Here \(C_{k+4}/C_{k+3}=(4k+14)/(k+5)\ge3\) for every \(k\ge1\). This rules out even a tie.

**Exact loss and trend.** The direct chord checks agreed with the proposed retention condition: hit \(P\), and either hit \(Q\) or contain \(\ell\). Its inclusion–exclusion loss simplifies to
\[
D=2A(M,k)-2A(M-2,k)-\binom{2k+7}{3}+\binom{2k+7}{2}+4k+4.
\]
Indeed, \(J(r,L)\) also counts Dyck paths of length \(2r\) with no up-down peak starting in positions \(1,\ldots,L\): forcing any \(i\) nonadjacent such peaks and deleting them leaves \(C_{r-i}\) paths. Avoidance forces \(L+1\) initial up-steps, so the ballot count gives \(J(r,L)=\binom{2r-L-1}{r}-\binom{2r-L-1}{r+1}\). The exact loss formula also gave negative gains at \(k=8,16,32\).

The completed size approaches the star size **in ratio only**. The Catalan moment estimate for \(A\) gives \(D=\Theta(12^k/k^{3/2})\), versus \(|X|=\Theta(4^k/k^{3/2})\). Thus the absolute deficit grows, even as its fraction of the star tends to zero.
