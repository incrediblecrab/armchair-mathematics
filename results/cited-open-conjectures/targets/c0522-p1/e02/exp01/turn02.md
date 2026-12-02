REPORT:

**The rooted diameter-three hypothesis is ruled out.** At \((k,\nu)=(4,16)\), all 11 isomorphism types of the four-vertex pool gave UNSAT, even when saturation was required for only a subset of the missing edges. The UNSAT proofs were independently checked by unit propagation (4,115 proof additions in total). No counterexample exists in this family.

The obstruction is a shortage of neighbors. Write the root sides as \(\{x,a,b\}\) and \(B=\{y\}\cup P\), with \(xy\) missing. Then \(N_H(a)=N_H(b)=B\). Call an outsider \(z\) *light* if it sees at most one vertex of \(B\). Inserting \(az\) gives its endpoints at most one common neighbor. Of the six enumerated Tutte patterns, only \(K_{3,5}\) can then be created. If \(z\) were on its three-side, its two companions would lie in \(B\); their five required neighbors exhaust their degree bound and include \(b\), but \(zb\) is absent. Thus \(a\) must be on the three-side. Its two companions must each see \(z\) and the same four vertices of \(B\). Neither can lie in \(B\), since it would also see \(a\), nor can either be \(b\). At most one is \(x\), so **each obstructed insertion needs an outsider with four neighbors in \(B\)**. That outsider has only one degree slot outside \(B\), so it cannot serve two different light vertices.

Let \(L\) count light outsiders, \(Q\) count outsiders with four neighbors in \(B\), and \(m=|E(H[P])|\). Counting edges from \(B\) to the eight outsiders gives
\[
2(8-L)+2Q\ \le\ |E_H(B,\mathrm{outsiders})|\ \le\ 11-2m.
\]
Hence \(L-Q\ge 3+m\). At least that many edges \(az\) of \(G\) are **dispensable**: deleting any one leaves every 8-set matchable. The graph remains connected (minimum degree at least 9), so it remains 4-extendable under the stated definition.

An independent enumeration of 32,023 relaxed incidence profiles confirmed the shortage: the smallest certified number of dispensable \(az\) edges was 3 for an empty pool, 4 for a one-edge pool, and 8 for a four-cycle. This excludes the rooted search, not diameter-two complements or the conjecture in general.
