REPORT:

The \(\mathrm{Co}_1\) action on \(8{,}292{,}375\) Leech lattice frames is **not a counterexample**. Its exact derangement proportion is
\[
\delta=\frac{2{,}340{,}281{,}638{,}782{,}500{,}864}{4{,}157{,}776{,}806{,}543{,}360{,}000}
=\frac{4{,}410{,}803{,}344}{7{,}836{,}294{,}375}\approx0.56287.
\]
Thus \(325D-89|\mathrm{Co}_1|=390{,}549{,}396{,}821{,}953{,}740{,}800>0\).

**Exact count.** For the frame stabilizer \(H=2^{11}\!:\!M_{24}\), let \(a_k\) count elements of \(H\) fixing exactly \(k\) frames. Double-counting pairs \((g,F)\) with \(gF=F\) gives exactly \(8{,}292{,}375\,a_k/k\) ambient elements fixing \(k>0\) frames. I computed \(a_k\) over all \(2{,}048\) signed lifts of representatives of the rational conjugacy classes of \(M_{24}\), weighted by class size. Two calculations agreed in every bin: one enumerated the frame vectors in each binary Leech fixed space; the other counted singular vectors there and subtracted zero and the fixed minimal-vector pairs. At the identity both gave \(2^{24}-1-98{,}280-8{,}386{,}560=8{,}292{,}375\). The ambient zero bin is the numerator above. No stored fusion table was available, so this is an incidence count, not an ATLAS-labelled list of missed classes.

**Short exclusion certificate.** The same incidence identity gives \(\delta=\mathbb E_{h\in H}[1-1/\mathrm{fix}(h)]\). Just four disjoint cycle types of the projection to \(M_{24}\) already suffice:

| Cycle type | Fraction of \(H\) | Fixed frames among the 2,048 lifts | Contribution to \(\delta\) |
|---|---:|---|---:|
| \(1,2,7,14\) | \(1/7\) | 1,024 fix 2; 1,024 fix 6 | \(2/21\) |
| \(1,3,5,15\) | \(2/15\) | 1,024 fix 2; 1,024 fix 6 | \(4/45\) |
| \(3,21\) | \(2/21\) | All fix 2 | \(1/21\) |
| \(12,12\) | \(1/12\) | All fix 3 | \(1/18\) |

These contributions sum to \(181/630\), which exceeds \(89/325\) by \(551/40{,}950\) before any other type is counted. This rules out the frame action; it does not settle the universal question.
