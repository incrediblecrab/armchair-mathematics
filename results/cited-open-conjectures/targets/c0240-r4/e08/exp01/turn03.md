REPORT:

**No counterexample exists for \(n=21,\ |B|=12\).** For every one of the \(\binom{21}{12}=293{,}930\) labelled sets \(B\), the exact maximum is **512**: the upper bounds below match the 512 subsets containing a fixed translate of \(B\). The maximum density is therefore \(2^{-12}\). This settles the tested case, not the general conjecture.

| Occupied triples \(\lvert U\rvert\) | Exact seven-point fiber maximum | Affine classes certified by \(W\) | Remaining classes certified by anchor counts |
|---:|---:|---:|---:|
| 4 | 8 | 2 | 0 |
| 5 | 4 | 26 | 22 |
| 6 | 2 | 326 | 139 |
| 7 | 1 | 236 | 477 |
| **Total** | | **590** | **638** |

The fiber maxima came from exact agreement-clique enumeration for every labelled \(U\) of the indicated sizes. For each of the 590 successful representatives, the Turn 1 archive retains a basis index, and the computation independently checked \(\operatorname{rank}(L_t+W)=14\) for **all 21 shifts**, constructing \(L_t\) from the original coordinates. Each coset of \(W\) therefore contains at most one occupied projection. Multiplying the coset count by the fiber maximum gives \(2^{14-(12-|U|)}2^{7-|U|}=512\).

For the 638 remaining classes, **the largest eligible anchor pool was only 387 holes**, before imposing compatibility between pool members. This rules out 513: a hole with one witness confines the family to one 9-point block. If an anchor has exactly two witness blocks \(A,A'\), put \(C=A\cap A'\). Match every \(A\)-exclusive hole \(P\cup Q\), with \(P\subseteq C\) and \(\varnothing\ne Q\subseteq A\setminus C\), to \((C\setminus P)\cup f(Q)\) using a bijection of the two block differences. Their union contains the anchor but fits neither witness. Counting shared holes and at most one per matched pair gives at most 512. Thus a strict winner needs minimum witness multiplicity \(m\ge3\); every member must have at least \(m\) witnesses and share one with an anchor attaining \(m\). Those are exactly the pool conditions counted.

**The proposed \(W\) is useful but does not always exist.** For example, take \(B=\{0,1,\ldots,9,14,15\}\). Its required \(W\) has dimension 5. The triples at residues 0 and 1 modulo 7 are full, and residue 2 is the only double triple. Consequently \(L_0,L_7,L_{14}\) each have 512 vectors, and their union is the entire 10-dimensional space where both projected bits vanish at residues 0 and 1: the double triple cycles through the three parity conditions, whose kernels cover its two-bit space. Every 5-space meets that 10-space nontrivially in dimension 14. This obstruction applies to all **127 affine classes** with exactly one double triple. It defeats the rank construction, not the density bound.
