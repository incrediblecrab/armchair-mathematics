REPORT:
No counterexample exists in the proposed family at order 24 or 28. At both orders, the internal heavy arcs in just **one half** already require more cut witnesses than can coexist on the same joined graph. Neither the reverse matching nor the same-type fillings can repair this.

| Order | Labeled one-half heavy forests | No edge with both endpoints marked | Pass component capacity | Required / available charges |
|---:|---:|---:|---:|---:|
| 24 | 7,210,080 | 62,080 | 0 | 63 / 48 |
| 28 | 383,225,031 | 11,131,263 | 0 | 88 / 84 |

The obstruction is as follows. Fix one half and let \(B\) be the opposite half, of size \(b=2a\). Mark the four outgoing interface tails and four incoming interface heads in the fixed half. These are eight distinct vertices: a repeated tail or head in one direction would let at most three deletions sever that direction entirely.

For an internal heavy arc \(p\to q\), take a sole-crossing cut \((L,S,R)\). Charge each vertex of \(B\cap R\) to \(p\) and each vertex of \(B\cap L\) to \(q\). This gives at least \(b-3\) charges because \(|S|=3\). By Lemma 2.1, a fixed tail cannot receive the same opposite vertex twice, and neither can a fixed head. A marked tail has **zero** capacity for internal arcs: deleting the other three interface tails gives its interface arc a witness with \(R=B\). Dually, deleting the other three interface heads gives a marked head a witness with \(L=B\).

Thus the \(a+1\) internal heavy arcs require \((a+1)(b-3)\) charges, but the unmarked endpoints can receive only \((b-8)b\). This gives the two strict deficits in the table. The forest counts fix the eight marks and apply the same bound separately to each tree. The proposed two-path layout already fails in both halves: each contains a two-vertex internal component with both endpoints marked.

No filling survived to the deletion-set checks. This rules out **all** heavy-forest layouts of the specified join at these two orders, not just the proposed paths; it does not resolve the general \((k,k)\)-vertex question.
