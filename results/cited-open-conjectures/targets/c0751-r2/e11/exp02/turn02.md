REPORT:
**No counterexample exists in the repaired-core family.** All 30,192 labeled masks were exhausted over every real translation \(c\) with \(D\cap(c+B)=\varnothing\). Every such set has an odd plane direction.

| Antipodal pairs | Masks (symmetry representatives) | Placements passing 4 isolating normals | Disjoint placements passing all 7 binary normals | Odd projection size found for every survivor |
|---:|---:|---:|---:|---:|
| 4 | 3,060 (174) | 209,904 | 50,748 | 11 |
| 5 | 8,568 (438) | 688,200 | 169,128 | 13 |
| 6 | 18,564 (907) | 1,568,520 | 326,448 | 15 |

The placement counts are orbit-weighted. The search covers real translations: for at least three isolating normals \(u\), the core level set \(L=\{u\cdot b:b\in B\}\) contains zero and has odd size. An even projection then requires exactly one of \(0,1\) to hit the translated core, so \(u\cdot c\in(-L)\mathbin{\triangle}(1-L)\). Those three normals have determinant \(\pm1\), so enumerating the allowed triples gives every possible \(c\).

All **546,324** disjoint seven-normal survivors had a singly determined secant. For each representative placement, the computation constructed an integer normal perpendicular to such a secant and verified directly that \(m_S(u)=|S|-1\). For example, take \(c=(-2,5,0)\) and radii \(e_1,2e_1,e_2,4(e_2-e_1)\), with both signs. For \(u=(2,-1,0)\), the distinct levels are
\[
\{-21,-13,-11,-10,-8,-7,-5,-1,0,2,3\}.
\]

The four-site repair therefore fails at every tested size, before any exceptional cross-product normals are needed. This supports a positive answer within the stated family; it does not settle Question 1.1 in general.
