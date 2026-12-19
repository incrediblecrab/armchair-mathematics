REPORT:

No counterexample was found at \(k=3\). The two rails give every vertex degree pair \((d^-,d^+)=(3,4)\) or \((4,3)\), as intended. The obstruction was **minimality**: a heavy arc could be deleted without destroying strong 3-connectivity. Each deletion test removed one occurrence, not its entire periodic orbit.

| Search | Eligible parameters | Strongly 3-connected | Heavy-arc result |
|---|---:|---:|---|
| Forward cycle powers with matching | 15,642 | 15,642 | No heavy arc was critical. |
| Periodic tree switches | 480,390 | 451,212 | Exactly 1,496 strong instances had one critical heavy orbit; the rest had none. |
| Counter-rotating rails, unrestricted chord span | 17 period/repetition scopes | All 17 admitted a strong graph with every matching arc critical | Requiring **all** heavy arcs to be critical ruled out 16 scopes; \((p,t)=(5,3)\) remained unresolved. |

**An infinite range was excluded.** For counter-rotating rails of length \(m=pt\), period \(p\), and chord span at most \(b\), there is no counterexample for any \(m>2b\) when
\[
(p,b)\in\{(2,2),(3,2),(2,3),(4,2),(3,3)\}.
\]
The finite tests extend to all repetitions because a cut labeling of cost at most two changes its pair of rail labels at at most six column boundaries. When \(m>8(p+2b)\), there is a constant run of \(p+2b\) columns avoiding both endpoints of the deleted arc. Inserting or removing one period inside that run, with \(b\) columns of padding on either side, preserves the cut. This applies separately to intact cuts and to each single-arc deletion.

**Reproducible near miss.** At \((p,t)=(4,3)\), the exact minimum among heavy-forest-compatible templates was **three redundant heavy orbits**. One attainer has \(A_i=i,\ B_i=12+i\), with subscripts modulo 12. Include \(A_iA_{i+1}, B_iB_{i-1}, A_iB_i\). For tails \(0,1,2,3,12,13,14,15\), respectively, add the following pairs of heads and translate these arcs by four columns on both rails:
\[
(21,23),\ (0,11),\ (7,23),\ (5,6),\ (1,22),\ (17,22),\ (6,16),\ (4,16).
\]
The intact graph passed all 301 vertex-deletion sets of size at most two. Four of its seven heavy orbits were critical: for example, with \(L=\{0,12,23\}\), \(S=\{1,22\}\), and \(R\) the remainder, the sole \(L\to R\) arc is \(0\to21\). In contrast, \(0\to12\) has three internally disjoint detours:
\[
0\to23\to12,\qquad 0\to1\to13\to12,\qquad 0\to21\to18\to10\to22\to12.
\]
Thus any two vertex deletions sparing its endpoints leave a replacement path. The graph fails minimality despite having no \((3,3)\) vertex.

The tested short-period constructions look unpromising. Their failure is consistent with the proposed degree conclusion, but does not settle it for general digraphs.
