REPORT:
**The charge hypothesis is confirmed.** Every regular five-partite tournament with common partite size \(r\ge5\) has a \(5\)-balanced cycle, including the target \((c,r,k)=(5,16,5)\). At least \(386513/3145728\) of all selections of five vertices per class induce a Hamiltonian digraph. This closes the reported \(k=5\) gap; it does not settle the full conjecture. No counterexample was found.

The even convex charge is
\[
W(x)=\frac{w_{|x|}}{60},\qquad
(w_0,\ldots,w_{10})=(0,1,2,3,6,9,12,15,18,21,50).
\]
The **exact minimum** of \(\sum_v W(d^+(v)-10)\) over non-Hamiltonian selections is \(1\). For \(B\sim\mathrm{Bin}(20,\tfrac12)\), the exact binomial mean is
\[
25\mathbb E[W(B-10)]=\frac{2759215}{3145728}<1.
\]
By convex averaging, this upper-bounds the expected charge of a uniformly random selection in every regular ambient tournament. Each failed selection costs at least \(1\), giving the stated Hamiltonian fraction.

**Certificate of the local minimum.** Without a spanning cycle factor, exact integral min-cost flow covered all 3,842 Hall-deficiency templates up to class symmetry and arc reversal. In units of \(1/60\), the minima by Hall intersection size \(1,\ldots,5\) were respectively \(60,60,78,88,68\).

With a spanning cycle factor, the end-cut ordering was verified **on 25 vertices**, not inferred from the 20-vertex checks. For a factor minimizing first its number of cycles and then its sorted length list, the checks excluded both bad directions and both good directions on each of 91 pair length types, and excluded a directed triangle of bad directions on all 153 triple length types. Thus the cycles can be ordered so every backward arc \(y\to x\) satisfies \(\operatorname{class}(\operatorname{succ}(y))=\operatorname{class}(\operatorname{pred}(x))\). The replay checked 1,043 explicit Hamilton-cycle blockers and 1,020,994 reverse-unit-propagation additions. Manifest SHA-256: `c27d8ac5b604fc599182d55fed93d6743b83c5a9806bfe279bb6d59f9081c4b8`.

The unrefined cut LP missed the target: its exact optimum was \(559375/524288>1\). Only three profiles fell below charge \(60\) for the displayed weights: a short end of size \(3,4,\) or \(5\) with all its vertices in distinct classes. For such an end, the successor constraints allow at most four backward arcs from any single opposite cycle of length greater than 12. This raised the two-cycle lower bounds to \(74,60,62\), respectively. With three cycles and two short ends, the disjoint ends cost at least \(75\); all remaining cases admit a cut with both sides of size at least six, costing at least \(60\).

**Sharpness is local, not a counterexample.** Take five classes of size five, orient class \(i\) toward classes \(i+1,i+2\pmod5\), and reverse all ten outgoing arcs of one vertex. The resulting outdegrees are one \(0\), fourteen \(10\)s and ten \(11\)s. The sink rules out a Hamilton cycle, and the charge is exactly \((50+10)/60=1\). This orientation is not regular.
