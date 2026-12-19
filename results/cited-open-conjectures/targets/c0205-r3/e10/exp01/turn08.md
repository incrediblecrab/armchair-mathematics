REPORT:

**No counterexample exists in the specified order-14 profile.** With six outdegree-3 vertices, seven indegree-3 vertices, and the prescribed two-edge matching, zero cores can extend to a minimally strongly 3-connected digraph. This excludes one of the eleven order-14 profiles, not the other ten. It does not challenge the \(k=2\) theorem or settle the general \(k\ge3\) question.

Fix \(A=\{0,\ldots,5\}\), \(B=\{6,\ldots,12\}\), \(z=13\), and matching arcs \(0\to6,\ 1\to7\). The counts below are **labelled cores \(H=D-z\) per fixed exceptional label**, not isomorphism classes. For that label, the degree deficits uniquely determine the arcs incident with \(z\).

| Indegree-5 label | Raw degree-compatible cores | After leaf budget | After root slots and fixed-neighbor test | After all local degree slots |
|---|---:|---:|---:|---:|
| \(0\) (matched \(A\)) | 35087372942430265631359 | 31890380886179360640 | 4068249496063027200 | 0 |
| \(2\) (unmatched \(A\)) | 33369173808166777634080 | 27753601396988427840 | 3689439790221158400 | 0 |
| \(13\) (\(z\)) | 36290380526480113151184 | 46239210552431658240 | 0 | 0 |

**The decisive obstruction was a missing sole-crossing cut.** By the paper’s heavy-forest lemma, the 13 heavy arcs form a forest with two components on 15 split copies. At a degree-four forest leaf, a two-vertex shore on the leaf’s side is impossible: the leaf would have to use its other shore vertex and both separator vertices as light neighbors. That other shore vertex then has degree at least four in the tested direction but only three noncrossing slots. A degree-five leaf already needs a shore of size at least three.

Writing \(\delta_v\) for the high degree of a copy minus three, the paper’s disjoint-shore inequality propagates this extra unit from each degree-four leaf. Thus each component \(C\) must satisfy
\[
b(C)=\sum_{v\in C}\delta_v+\#\{\text{degree-four forest leaves in }C\}\le10.
\]
Only 234 forest types with the exception in \(A\), and 47 with it at \(z\), passed this budget and the degree capacities. For each leaf I enumerated every own shore of size \(3\) through \(3+10-b(C)\) and every two-vertex separator. In **every** type, at least three leaves had no placement accommodating the fixed heavy neighbors and required local degrees. This rejection did not need the mixed-cut rule or any assumption about the matching’s placement relative to the forest.

**Controls:** The independent enumeration reproduced the order-10–12 totals \(272,\ 2730,\ 14973\) and all five order-13 counts \(865,\ 4191,\ 541,\ 1202,\ 4970\), totaling \(11769\). No type at those orders passed the final local leaf-shore screen.

The exclusion is a structural enumeration, **not** a completed direct SCC replay. The final SCC/SAT cross-check stopped before solving: it screened the first component before loading the second component’s fixed neighbors and returned 69 preliminary types instead of 12. The two completed full-forest implementations agreed on 12 preliminary survivors and zero after the local degree test.
