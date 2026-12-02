REPORT:

**The action of \(G={}^2E_6(2)\) on \(G/\mathrm{Fi}_{22}\), of degree \(1{,}185{,}415{,}168\), is not a counterexample.** Its derangement proportion satisfies
\[
\delta\ \ge\ \frac{2}{17}+\frac{2}{19}+\frac{5}{49}
=\frac{5143}{15827}
=\frac{89}{325}+\frac{262872}{5143775}.
\]
This is an exact lower bound, not a computation of the full derangement proportion.

The certificate uses the fact that \(\mathrm{Fi}_{22}\) has no elements of order \(17\) or \(19\), and its Sylow \(7\)-subgroups have order \(7\). Thus every order-\(7\) subgroup meeting the stabilizer nontrivially is conjugate to the same Sylow subgroup. In \(G\), two types of order-\(7\) subgroups are distinguished by whether **6 or 12 roots vanish** on the subgroup. Elements whose \(7\)-part generates each type have mass exactly \(5/49\). Whichever type the stabilizer meets, the other contributes \(5/49\) in derangements.

I computed these masses by rational maximal tori in the simply connected cover. Its central kernel has order \(3\), so passage to \(G\) preserves the tested prime parts and their proportions. The following are all torus rows divisible by \(7\), \(17\), or \(19\); in particular, the three prime-divisibility events are disjoint.

| Torus order | Weyl centralizer \(c\) | Order-\(7\) lines: 6 roots vanish | Order-\(7\) lines: 12 roots vanish |
|---:|---:|---:|---:|
| 21 | 36 | 1 | 0 |
| 63 | 12 | 1 | 0 |
| 63 | 36 | 0 | 1 |
| 105 | 12 | 0 | 1 |
| 147 | 72 | 4 | 4 |
| 51 | 8 | 0 | 0 |
| 57 | 9 | 0 | 0 |

To reproduce the rows, enumerate conjugacy representatives \(w\) of \(W(E_6)\) on the simple coroot lattice. The twisted Weyl coset is \(-W\), so the torus order is \(|\det(I+2w)|\) and \(c=|C_W(w)|\). Enumerate lines in \(\ker(I+2w\bmod 7)\) and count the roots pairing to zero modulo \(7\) on each line.

Each row contributes its within-torus proportion divided by \(c\). This counts the whole group, not just semisimple elements: for each semisimple part, the number of rational maximal tori containing it equals the number of unipotent elements in its connected centralizer. Thus either \(7\)-type contributes
\[
\frac{6}{7\cdot36}+\frac{6}{7\cdot12}+\frac{24}{49\cdot72}=\frac5{49},
\]
while the last two rows contribute \(16/(17\cdot8)=2/17\) and \(18/(19\cdot9)=2/19\). No class fusion is needed to exclude this action; Question 2.24 in general remains unresolved by this test.
