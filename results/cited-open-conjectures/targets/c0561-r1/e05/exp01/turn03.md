REPORT:

**The common-basis hypothesis works. The exact maximum at \((n,d)=(12,5)\) is \(792=\binom{12}{5}\), without any symmetry restriction.** More generally, the conjectured bound holds whenever at most one rank strictly between \(d\) and \(n-d\) is occupied. This settles \(n=2d+2\) for every \(d\). No counterexample was found; the argument does not settle families occupying multiple interior ranks.

**Why the certificate works.** Let \(M\) be the members on the sole interior rank \(k\), and let \(W_{D,A}=1_{D\subseteq A}\) for all \(d\)-sets \(D\) and \(k\)-sets \(A\). Suppose a rational column dependence is supported on \(M\), with coefficients \(c_A\), and put \(h(S)=\sum_{A\in M:S\subseteq A}c_A\). The dependence gives \(h(D)=0\) at rank \(d\). For \(|S|<d\), summing over \(D\supseteq S\) gives \(\binom{k-|S|}{d-|S|}h(S)=0\). For \(|S|>d\), choose a trace \(T\subseteq S\) missing from \(M|_S\). Then
\[
0=\sum_{A\in M:A\cap S=T}c_A
 =\sum_{T\subseteq Y\subseteq S}(-1)^{|Y|-|T|}h(Y).
\]
The coefficient of \(h(S)\) is \(\pm1\), so induction gives \(h(S)=0\) through rank \(k\). There \(h(A)=c_A\). Thus the columns on \(M\) are independent.

Over \(\mathbb Q\), \(W\) has full row rank for \(d\le\min(k,n-k)\). One short proof is to compare a row relation on \(B\cup\{i\}\) and \(B\cup\{j\}\) for every \((k-1)\)-set \(B\) avoiding \(i,j\). Induction on \(d\), starting at zero, forces the coefficients on \(E\cup\{i\}\) and \(E\cup\{j\}\) to agree for every \((d-1)\)-set \(E\) avoiding \(i,j\). All coefficients are therefore equal, and evaluation on one \(k\)-set forces them to vanish.

Extend \(M\) to a column basis \(K\). The upper matrix \(U_{D,A}=1_{A\cap D=\varnothing}\) has the same row space: inclusion–exclusion expresses each upper row using containment rows of degrees at most \(d\), and double counting as above expresses the lower-degree rows using \(W\). Complementing columns gives \(U\) full row rank as well. Hence **both minors on \(K\) are nonsingular**. A nonzero determinant term in each gives containment matchings from rank \(d\) to \(K\) and from \(K\) to rank \(n-d\). Adjacent-rank matchings toward the middle cover every outer set (Hall’s condition follows by counting edges). The resulting \(\binom nd\) chains cover every possible member of the family, and Sperner permits at most one per chain.

**Exact computation at \((12,5,6)\).** Both matrices had shape \(792\times924\). Indexing entries by intersection size \(0,\ldots,5\), the integer coefficients \((-10,4,-3,4,-10,60)\) gave a right-inverse certificate \(WR=420I\); \((10,-2,1,-1,2,-10)\) gave \(GW=60U\) and \(GU=60W\). All 64 missing-trace identities on one six-set were checked on all 924 columns, covering every six-set by relabeling.

In the mixed test with rank counts \((1,456,1)\) on ranks \(5,6,7\), direct traces gave 360 shattered five-sets and **zero** shattered six-sets. Extending the 456 columns by 336 produced two minors with determinant \(7\bmod 1009\). The resulting 792 chains covered all 458 members on distinct chains. Finally, the complete five-layer attains the bound: it has 792 members, shatters all 792 five-sets, and shatters no six-set.
