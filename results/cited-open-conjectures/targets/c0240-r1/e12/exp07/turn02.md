REPORT:

No counterexample: for every \(s\in\mathbb Z_{11}\), the unrestricted maximum is exactly **32,768**, with density \(32,768/2^{33}=2^{-18}=2^{-|B_s|}\). All **363** parameter–translate pairs had binary rank 15. This rules out the entire two-spacing family as a source of a strict win; it does not settle the general conjecture.

**Reproducible certificate.** Identify \(j\in\mathbb Z_{33}\) with \((c,r)=(j\bmod 3,j\bmod 11)\). Let \(D_s\) have all rows in column 0, rows \(\{0,1\}\) in column 1, and rows \(\{s,s+2\}\) in column 2. Set \(B_s=\mathbb Z_{33}\setminus D_s\). Label each point by
\[
L_s(c,r)=(e_r,k_c v_r)\in\mathbb F_2^{11}\oplus\mathbb F_{16},
\qquad (k_0,k_1,k_2)=(0,1,6),
\]
where \(e_r\) is the row unit vector. Field elements are encoded by polynomial coefficient bits modulo \(x^4+x+1\), so \(6=x^2+x\).

| \(s\) | \(v_0,\ldots,v_{10}\) |
|---:|---|
| 0 | 1, 14, 8, 11, 2, 3, 8, 11, 6, 8, 15 |
| 1 | 1, 13, 15, 6, 13, 15, 14, 7, 15, 5, 10 |
| 2 | 1, 12, 9, 13, 1, 12, 3, 13, 8, 10, 11 |
| 3 | 1, 5, 13, 4, 14, 2, 9, 4, 2, 3, 7 |
| 4 | 1, 7, 8, 5, 3, 1, 9, 2, 10, 4, 2 |
| 5 | 1, 3, 14, 2, 11, 4, 15, 5, 11, 3, 2 |

For \(s=0,\ldots,4\), the vector for \(10-s\) is \(v'_r=v_{1-r\bmod 11}\). Binary elimination on the 15 labels \(\{L_s(j+t):j\in D_s\}\) gave rank 15 for every \(s\) and every \(t\in\mathbb Z_{33}\), using one common shift across all columns.

**Why this proves the exact maximum.** If two distinct family members have omissions \(X,Y\), their intersection contains \(B_s+t\) exactly when \(X\cup Y\subseteq D_s+t\). Thus \(X\triangle Y\) is a nonempty subset of one verified basis, and its label XOR is nonzero. The map \(X\mapsto\bigoplus_{j\in X}L_s(j)\) is therefore injective on the omissions of any admissible family, giving the upper bound \(2^{15}\). All \(2^{15}\) omissions \(X\subseteq D_s\) attain it, since their complements all contain \(B_s\).
