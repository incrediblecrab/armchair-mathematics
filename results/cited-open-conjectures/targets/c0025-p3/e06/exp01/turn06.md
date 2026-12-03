REPORT: Neither involution action gives a counterexample on the ATLAS local data used in the computation. The exact lower bounds already exceed \(89/325\); they are **not** exact derangement proportions.

| Group | \(|G|\) | Lower bound \(D_0\) for \(D\) | \(D_0/|G|\) | \(325D_0-89|G|\) |
|---|---:|---:|---:|---:|
| Th | 90,745,943,887,872,000 | 26,413,653,159,936,000 | \(1263697/4341519\) | \(+508,048,270,958,592,000\) |
| Ly | 51,765,179,004,000,000 | 16,602,467,616,000,000 | \(813368/2536017\) | \(+788,701,043,844,000,000\) |

Both groups have a single ATLAS involution class, \(2A\). An element fixes an involution under conjugation exactly when its centralizer contains one, equivalently when its centralizer has even order. The following odd-centralizer classes therefore contribute their **entire** sizes to \(D\).

| Group | Classes counted | Centralizer order | Size of each class |
|---|---|---:|---:|
| Th | \(13A,39A,39B\) | 39 | 2,326,819,074,048,000 |
| Th | \(19A\) | 19 | 4,776,102,309,888,000 |
| Th | \(21A\) | 21 | 4,321,235,423,232,000 |
| Th | \(31A,31B\) | 31 | 2,927,288,512,512,000 |
| Ly | \(31A\)–\(31E\) | 31 | 1,669,844,484,000,000 |
| Ly | two order-33 classes with \(3A\) part | 33 | 1,568,641,788,000,000 |
| Ly | \(37A,37B\) | 37 | 1,399,058,892,000,000 |
| Ly | \(67A,67B,67C\) | 67 | 772,614,612,000,000 |

**Ly is excluded by these rows alone.** The two order-33 classes matter: the prime-order subtotal \(19990/76849\) is below the benchmark. In \(C_{\mathrm{Ly}}(z)=3.\mathrm{McL}\) for \(z\in3A\), the two self-centralizing order-11 classes of \(\mathrm{McL}\) lift to two classes of order-11 elements \(y\). Each \(zy\) has centralizer of order 33. The two classes cannot fuse in Ly: a conjugator between their representatives must fix their common 3-part \(z\).

**Th needs an additional \(3\)-power contribution.** Let \(s\) be the proportion of elements of order 9 or 27 and \(M=3^{10}\). The order-3 centralizers used were \(64\cdot7\cdot13\cdot3^7,\ 80\cdot3^7,\ 8\cdot3^{10}\). The order-9 and order-27 centralizers divide \(8M\), so \(8Ms\) is an integer. Since 27 is the largest 3-power order, Frobenius’s divisibility theorem applied to \(x^M=1\), after subtracting the identity and the three order-3 classes, gives
\[
8Ms\equiv 56133\pmod{59049},\qquad s\ge\frac{77}{648}.
\]
All order-27 elements are missed, since Th has no element of order 54. The involution centralizer \(2^{1+8}.A_9\) has two order-9 classes, with centralizer orders 18 and 72 there. Hence the ambient order-9 classes that **fix** an involution contribute at most \(1/18+1/72\). The missed proportion at orders 9 and 27 is therefore at least \(77/648-1/18-1/72=4/81\). Adding this to the seven listed Th classes gives the stated bound without choosing among the reconstructed class-size patterns.

The GAP tables were unavailable, so I did not independently verify their involution rows or recover the requested **complete** missed-class lists and exact \(D\)'s. The exclusions use the stated local data; they do not establish Question 2.24 for other actions.
