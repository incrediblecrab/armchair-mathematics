**I have no counterexample.** The unitary-frame test gives an exact non-counterexample at \(n=4\): \(\delta(\mathrm{PSU}_4(2))=31/80>89/325\) in that action. For the other candidates, the following classical sources and techniques narrow the computation, but I do not have a certified missed-class count.

**\(F_4(2)\): use character fusion, not the Weyl-group proportion.** The relevant sources are the *Atlas of Finite Groups* (1985) for ordinary character tables and Carter’s *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters* (1985) for the distinction between torus types and element classes. For an actual fusion \(f\) from \(H=\mathrm{Sp}_8(2)\) to \(G=F_4(2)\), the coset permutation character satisfies
\[
(1_H^G)(x)=|C_G(x)|\sum_{[h]_H:\,f([h]_H)=[x]_G}\frac1{|C_H(h)|}.
\]
Thus a missed class contributes exactly \(1/|C_G(x)|\) to \(\delta\). **A unique fusion is not necessary:** if an exhaustive list of possible fusions gives the same missed mass for each candidate, that mass is certified even if the class labels remain ambiguous. Compute each image separately. I do not recall a verified fusion for this embedding and would not infer one from the subgroup name alone.

**\(\Omega_7(3)\) and \(\Omega_9(3)\): use Wall’s orthogonal class data and restricted-form ranks.** G. E. Wall’s “On the conjugacy classes in the unitary, symplectic and orthogonal groups” (1963) is the classical source. For each matrix representative, restrict \(Q\) separately to \(\ker(g-I)\) and \(\ker(g+I)\). Over \(\mathbf F_3\) no vector enumeration is needed: rank zero hits neither nonsingular norm; rank one hits just the sign of its nonzero diagonal coefficient; rank at least two hits both. Indeed, two opposite diagonal coefficients already give both signs, while two equal coefficients \(a\) give \(a\) and \(2a=-a\). Take the union of the two sign records **after** testing the eigenspaces, since a sum of opposite-sign eigenvectors need not span a fixed line. The spinor norm can be computed as the product of the reflecting-vector norms in a reflection decomposition, modulo squares. Independent checks on the two orbit degrees are \(351,378\) in dimension seven and \(3240,3321\) in dimension nine; which degree is called norm \(1\) depends on the normalization of \(Q\).

**\(\mathrm{PSU}_n(2)\): Wall’s unitary classification gives a small exact benchmark.** For \(n=4\), the table lists the full-isometry-group centralizer orders of the **new** determinant-one classes contributed by each cycle shape. Repeated orders denote distinct classes. The entries come from factoring the labeled cycle blocks \(x^\ell-c\) and applying the unitary centralizer formula to their elementary divisors.

| Cycle shape | \(\lvert C_{\mathrm U_4(2)}(g)\rvert\) for new classes |
|---|---|
| \(1^4\) | \(77760,1944,1944,162,324\) |
| \(2,1,1\) | \(1728,54,216,216,108,108\) |
| \(2,2\) | \(288,36\) |
| \(3,1\) | \(27,27\) |
| \(4\) | \(24\) |

The \(3,1\) row illustrates why deduplication matters. A 3-cycle of product \(1\) has all three cube roots of unity as eigenvalues and gives a class already in the \(1^4\) row. Each nontrivial cycle product instead gives an irreducible cubic block with centralizer order \(2^3+1=9\), and the singleton contributes a factor of \(3\). The frame stabilizer surjects onto the determinant group, so every retained full-unitary class is covered in its entirety, even if it splits in the special unitary group. Consequently the covered fraction is three times the sum of the reciprocals in the table, namely \(49/80\). This certifies the \(31/80\) derangement proportion for \(n=4\), not a bound for the larger frame actions.
