REPORT:
**All 20 composite-order classes failed the latin row test:** 5 for \(\mathrm{PSL}_3(3)\) and 15 for \(\mathrm{PSL}_3(4)\). The enumeration covered every invertible projective matrix \(A\) up to congruence by \(\mathrm{PSL}_3(q)\).

| \(q\) | Order of \(A\tau\) | Class size | Distinct outputs in the row at \(A\) (number of classes) |
|---:|---:|---:|:---|
| 3 | 4 | 234 | 105 (1) |
| 3 | 6 | 1,872 | 1,266 (1) |
| 3 | 8 | 1,404 | 949 (1) |
| 3 | 12 | 936 | 480 (1), 504 (1) |
| 4 | 6 | 6,720 | 4,691 (3) |
| 4 | 8 | 2,520 | 1,382 (3), 1,414 (3) |
| 4 | 10 | 4,032 | 2,616 (6) |

**The same collision occurred in every class.** For each representative \(A\), the scan found a determinant-one \(t\) with \([tAt^{\mathsf T}]=[A^{\mathsf T}]\) and verified \([A^{\mathsf T}]\ne[A]\). These distinct columns give the same row entry, even before projective normalization:
\[
L_A(A)=A A^{-\mathsf T} A^{\mathsf T}=A
      =A^{\mathsf T} A^{-\mathsf T} A=L_A(A^{\mathsf T}).
\]
For example, \(A=\left(\begin{smallmatrix}0&0&1\\0&1&0\\1&1&0\end{smallmatrix}\right)\) gives this collision over both fields: \(A\tau\) has order 6 over \(\mathbb F_3\) and order 8 over \(\mathbb F_4\).

No class reached the orbit-sum search. This rules out the proposed family, regardless of coefficient or support bounds; it does not settle the finite latin augmentation conjecture.
