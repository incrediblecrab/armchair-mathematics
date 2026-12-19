REPORT:

**Neither coset construction tiles.** The exact incidence matrices have size \(360\times360\) in degree 9 and \(3600\times3600\) in degree 10. Every column covers 36 and 45 distinct odd cosets, respectively. The obstruction in both cases is that no selection of columns can cover every row exactly once.

**Degree 9.** Let \(K=S_5\times S_2\times S_2\) permute consecutive blocks of positions. The orbit of \(H\) under left multiplication by \(K\) contains 120 odd rows. Each even column covers either 10 or 16 of those rows. If \(a\) of the ten selected columns cover 16, exact coverage requires \(100+6a=120\), forcing \(a=10/3\).

**Degree 10.** Use \(K=S_4\times S_4\times S_2\) on consecutive positions. Assign weight \(-7\) to the odd rows in the \(K\)-orbit of \(H\), weight \(1\) to the odd rows in the three orbits seeded by `0123456879`, `0123456978`, and `0129345768`, and zero elsewhere. These seeds are zero-based one-line coset representatives: points \(0,\ldots,7\) encode binary polynomial coefficients modulo \(u^3+u+1\), point 8 is infinity, and \(H\) fixes point 9. The four orbits contain \(144,576,576,576\) odd rows, so the total row weight is \(720\). Summing weights over the rows \(tgH\) for all 45 transpositions gives only \(-59,-9,\) or \(16\) for every even column. All three are \(16\bmod25\). Thus 80 columns have total weight \(5\bmod25\), whereas covering every odd row once requires \(720\equiv20\bmod25\).

These certificates impose no symmetry on the **selection** of cosets; the \(K\)-orbits only group row equations. The \(\mathrm{PSL}(2,8)\) hypothesis is therefore ruled out in both degrees. There is no counterexample here, and this computation does not settle the conjecture for all \(n\ge4\).
