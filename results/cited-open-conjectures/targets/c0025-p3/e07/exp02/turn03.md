REPORT:

**The action of \(\mathrm{HN}\) on the \(1{,}140{,}000\) cosets of \(A_{12}\) is not a counterexample.** At least \(81{,}713{,}331{,}577{,}999\) of its \(273{,}030{,}912{,}000{,}000\) elements are derangements, giving
\[
\delta\ \ge\ \frac{7{,}428{,}484{,}688{,}909}{24{,}820{,}992{,}000{,}000}
\ >\ \frac{89}{325}.
\]
The HN class table and stored fusion were unavailable, so this is a lower bound, not an exact value of \(\delta\). It suffices to decide this action.

**Certificate.** Write \(H=A_{12}\), \(n=1{,}140{,}000\), and let \(f(h)\) count the cosets fixed by \(h\). Counting pairs consisting of an element and a coset it fixes, with weight \(1/f(h)\), counts each nonderangement exactly once. Since all \(n\) coset stabilizers are conjugate,
\[
\delta=\frac1{|H|}\sum_{h\in H}\left(1-\frac1{f(h)}\right).
\]
Every \(h\in H\) fixes \(H\). If \(h\) has order \(p^a\), every nonsingleton orbit of \(\langle h\rangle\) has size divisible by \(p\), so \(f(h)\equiv n\pmod p\). In particular, an element of order \(11\) in \(H\) fixes **at least four** cosets because \(n\equiv4\pmod{11}\).

Enumerating even cycle types on 12 letters gives the order set \(\{1,2,3,4,5,6,7,8,9,10,11,12,14,15,20,21,30,35\}\). The orders contributing a positive lower bound are:

| Order \(m\) | Elements of order \(m\) in \(H\) | Lower bound on \(f(h)\) |
|---:|---:|---:|
| 1 | 1 | 1,140,000 |
| 2 | 63,855 | 2 |
| 3 | 776,600 | 3 |
| 4 | 3,825,360 | 2 |
| 5 | 4,809,024 | 5 |
| 8 | 29,937,600 | 2 |
| 9 | 26,611,200 | 3 |
| 11 | 43,545,600 | 4 |

The counts sum \(12!/\prod_j(j^{a_j}a_j!)\) over even cycle types with \(a_j\) cycles of length \(j\) and order \(m\). Substituting the table into the identity and using \(f(h)\ge1\) for every omitted order gives the stated bound. No HN class was assumed to meet \(A_{12}\) merely because its order occurs there.
