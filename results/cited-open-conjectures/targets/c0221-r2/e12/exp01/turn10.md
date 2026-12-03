REPORT:

**The spanning hypothesis is false, but none of the missing relations obstructs a lift.** For \(G(3,5)\), \(\ell=2\), and ordered column residues \((0,0,1,1,2)\), the quotient \(\ker A/(\ker J+\operatorname{im}K)\) has dimension **5** at \((8,8)\) and **33** at \((10,9)\), summed over the four swap sectors. Nevertheless, the formal and classical harmonic dimensions are exactly **165** and **111**, respectively, in those bidegrees. There is no counterexample to Conjecture 1.1 in either block.

The signs are the eigenvalues of \((12)\) and \((34)\), in that order. The quotient dimension is \(\Delta=\operatorname{rank}J-\operatorname{rank}A-\operatorname{rank}(JK)\). All ranks below are in characteristic zero.

| Bidegree | Signs | Rank \(J\) | Rank \(JK\) | Rank \(A\) | \(\Delta\) | Rank at formal \(q\) | Harmonic dimension |
|---|---|---:|---:|---:|---:|---:|---:|
| \((8,8)\) | \(+,+\) | 1696 | 702 | 994 | 0 | 994 | 26 |
| \((8,8)\) | \(+,-\) | 1243 | 454 | 789 | 0 | 789 | 37 |
| \((8,8)\) | \(-,+\) | 1159 | 384 | 772 | 3 | 772 | 42 |
| \((8,8)\) | \(-,-\) | 801 | 210 | 589 | 2 | 589 | 60 |
| \((10,9)\) | \(+,+\) | 5749 | 2983 | 2766 | 0 | 2766 | 15 |
| \((10,9)\) | \(+,-\) | 4531 | 2189 | 2342 | 0 | 2342 | 26 |
| \((10,9)\) | \(-,+\) | 4350 | 2009 | 2324 | 17 | 2324 | 28 |
| \((10,9)\) | \(-,-\) | 3326 | 1378 | 1932 | 16 | 1932 | 42 |

**Certificate for failure of spanning.** Take \((8,8)\), signs \((-,+)\). Use source columns \(e_dX^a\) of the specified residue and bidegree, retaining all feasible positive orders \(3,6,9,12\). Send each column to the five tagged monomials \((h,X^ax_h^d)\) for \(J\), and forget the tags and sum for \(A\). Project by the two swap signs. For \(K\), use all columns \(e_dP_eX^a-e_eP_dX^a\) with \(d<e\). Rational elimination gives \(\operatorname{rank}J-\operatorname{rank}A=1159-772=387\), but \(\operatorname{rank}(JK)=384\). Thus the three missing classes are not a finite-field artifact.

**Certificate that the missing classes lift.** In each strict sector I computed the rank of the normalized pencil \(M(q)=\sum_h(1+qH_h)J_h\) over \(\mathbb Q(q)\), not just at sampled values. For total degree \(N\), split by two-row shapes \((N-b,b)\); each occurs with weight multiplicity one at the tested middle bidegree. Represent an order-\(s\) source by a sixth column of degree \(s\). On standard two-row tableaux, \(J_h\) substitutes column \(h\) for the sixth column, and the normalized weight is \(1+q\) times the output column total **in the sense \(1+q\,|a_h+d|\)**. After swap projection, exact polynomial row reduction to distinct leading positions gave the formal ranks in the table.

In particular, for any quotient representative \(z\in\ker A\), choose a maximal nonsingular classical minor \(A_{I,C}\). With \(E_C\) denoting insertion into coordinates \(C\), an exact lift in normalized coordinates is
\[
z(q)=z-E_C\,M(q)_{I,C}^{-1}(M(q)z)_I.
\]
It is regular at zero and specializes to \(z\). It kills rows \(I\) by construction and all other rows by the certified formal rank equality. Thus the growth from 5 to 33 missing classes measures a failure of the proposed generators, **not** a loss of harmonics.
