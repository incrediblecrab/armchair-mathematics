REPORT:

**Both branches are exhausted.** No minimally strongly 3-connected digraph has this profile: seven vertices of degree `(out,in)=(3,4)`, seven of degree `(4,3)`, four \(X\to Y\) arcs, and eleven heavy \(Y\to X\) arcs. This rules out the proposed counterexample family, not the general \(k\ge3\) analogue.

The search covered **155 heavy-forest shapes** and **161,700 labelled interfaces** of matching number at least three. For each heavy arc, it enumerated cuts \((L,S,R)\) with \(|S|=2\) and that arc as the sole \(L\to R\) crossing. Requiring the disjoint shores of Lemma 2.1 at each shared head or tail eliminated **all 155 shapes in the pure-witness branch** and left just three in the mixed branch.

| Remaining component orders | Interfaces supporting all 11 arcs separately before disjoint-shore pruning | Maximum support on one interface after pruning | Interfaces attaining that maximum |
|---|---:|---:|---:|
| \(3,3,8\) | 12,614 | 9/11 | 460 |
| \(4,4,6\) | 10,935 | 9/11 | 163 |
| \(4,5,5\) | 11,027 | 9/11 | 96 |

The distinction is decisive: thousands of interfaces appeared to support every arc when witnesses could use separate completions, but **none retained eleven marks compatible with the necessary shore constraints**. A joint SAT formulation using one adjacency was also UNSAT on all three finalists. A separate proof audit checked **68,085 RUP additions for 152 of 155 shapes**; three hit its budget and are covered by the enumeration, not counted as checked SAT proofs.

In twelve high-support forest/interface pairs tested for actual joint coverage, the best attained **2/11** critical heavy arcs. One attainer has successor bitmasks, in vertex order \(0,\ldots,13\) with bit \(j\) denoting successor \(j\):
`[6148,2057,8202,112,100,82,49,1793,1665,1410,6150,8716,8344,4448]`.
It passed **all 106 vertex-deletion checks**. Only \(9\to1\) and \(12\to4\) were heavy-critical: after deleting the respective arc, separators \(\{0,10\}\) and \(\{3,13\}\) block the tail from reaching the head. The other nine heavy arcs were removable. This is a verified near miss, not a counterexample.
