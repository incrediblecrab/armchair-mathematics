REPORT:

**Neither projective-involution action is a counterexample.** Including the elements that send \(J\) to \(-J\) reduces the derangement proportion in both cases, but both exact values still exceed \(2/3\), hence \(89/325\).

| Projective group | Action degree | Lifted classes meeting \(U_m(q)\) | Classes added by the second coset | Missing lifted classes | Exact \(\delta\) |
|---|---:|---:|---:|---:|---:|
| \(\operatorname{PSp}_6(3)\) | 189,540 | 29 | 2 | 110 | \(7773209/10235160\) |
| \(\operatorname{PSp}_4(7)\) | 51,450 | 31 | 3 | 60 | \(361604/540225\) |

**Exact certificate.** The following are centralizer orders \(c\) in the ambient **symplectic** group. Each entry in row \(k\) represents exactly \(k\) missing conjugacy classes with that centralizer order. Thus each entry contributes \(k/c\) to \(\delta\): a class misses the lifted stabilizer precisely when its elements fix no projective conjugate of \(J\). Quotienting by \(\{\pm I\}\) leaves this proportion unchanged.

| \(k\) | \(c\) in \(\operatorname{Sp}_6(3)\) | \(c\) in \(\operatorname{Sp}_4(7)\) |
|---:|---|---|
| 2 | 40, 144, 2592, 209952 | 42, 196, 4116 |
| 4 | 26, 48, 54, 240, 648, 1296, 3888, 5184, 31104, 34992, 311040, 25194240 | 98, 2016, 4704, 230496 |
| 6 | 432 | 48 |
| 8 | 60, 72, 108, 576, 972, 7776 | 84 |
| 12 | — | 50, 112 |

Summing gives respectively \(6964795264/9170703360\) and \(185141248/276595200\), which reduce to the fractions above. The twelve irreducible quartic classes at \(q=7\) contribute \(12/50=6/25\), as predicted.

**How the classes were distinguished.** I enumerated Wall’s symplectic signed Jordan types over the 27 and 49 monic reciprocal characteristic polynomials with constant term one, respectively. A class meets \(U_m(q)\) exactly when its centralizer contains a square root of \(-I\): all symplectic square roots induce equivalent Hermitian forms and hence are conjugate. On the centralizer factors, the square-root test is \(4\mid Q-1\) or \(s\) even for \(\mathrm{GL}_s(Q)\), and \(4\mid Q+1\) or \(s\) even for \(\mathrm U_s(Q)\). Symplectic factors always pass. For the orthogonal multiplicity spaces at even Jordan block sizes over eigenvalues \(\pm1\), the dimension must be even **and the form determinant square**. The test lifts through the odd-order unipotent radical since \(-I\) is central.

**Which classes the second coset adds.** Among the classes failing that test, retaining those symplectically conjugate to their negative leaves exactly the following; each has an explicit anticommuting square root of \(-I\). In both groups take
\[
u_t\perp(-u_t),\qquad u_t=\begin{pmatrix}1&t\\0&1\end{pmatrix},\qquad t=1,-1.
\]
At \(q=3\), append multiplication by \(i\) on the third plane \(\mathbf F_9\), where \(i^2=-1\). On the paired planes the witness is \((v,w)\mapsto(-w,v)\); on the appended plane use \(z\mapsto a z^3\) with \(a^4=-1\). These two added classes have centralizer order 144 at \(q=3\) and 196 at \(q=7\). The one further class at \(q=7\) is \(s\perp(-s)\) with \(s=\operatorname{diag}(2,4)\); the same plane swap works, and its centralizer order is 36.

Thus using only the unitary subgroup would overcount derangements by exactly \(1/72\) and \(67/1764\), respectively. The full-stabilizer computation excludes both proposed parameters without settling Question 2.24 in general.
