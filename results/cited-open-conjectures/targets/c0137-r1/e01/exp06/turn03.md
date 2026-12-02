REPORT:

**No counterexample occurs in this family.** For \(k=1,3,5,7,11\), the non-cyclotomic part is the entire sum and is irreducible over \(\mathbb Q\), of degree \(480,1440,2400,3360,5280\), respectively. The same certificate excludes every \(k=3^a5^b7^c11^d\), without settling the conjecture outside this family.

Define \(E(Y)=\sum_{j=0}^{240}([x^{2j}]\Phi_{1155}(x))Y^j\). Exact factorization over \(\mathbb Q\) returned \(E\) itself with multiplicity one. None of the 31 cyclotomic polynomials of degree 240 equaled \(E\), so \(G=E\). For all five tested \(k\), direct coefficient comparison verified
\[
\Phi_{1155k}(x)+\Phi_{2310k}(x)=2E(x^{2k}).
\]
Lemma 3.4 extends this identity to the stated family. No cyclotomic factor is introduced by substitution: a root of unity of \(E(x^{2k})\) would give one of \(E\).

The exact witnesses below certify irreducibility after substitution. Each row has \(E(t)=0\bmod p\); the last two columns are residues modulo \(p\).

| \(r\) | \(p\) | \(t\) | \(E'(t)\) | \(t^{(p-1)/r}\) |
|---:|---:|---:|---:|---:|
| 2 | 23 | 15 | 18 | 22 |
| 3 | 73 | 40 | 28 | 8 |
| 5 | 41 | 4 | 8 | 18 |
| 7 | 239 | 39 | 119 | 100 |
| 11 | 23 | 15 | 18 | 18 |

Let \(\alpha=Y\bmod E\) in \(K=\mathbb Q[Y]/(E)\). In each row, \(E'(t)\ne0\bmod p\), so Hensel lifting gives an embedding \(K\hookrightarrow\mathbb Q_p\) under which \(\alpha\) reduces to \(t\). The last column is never \(1\), so \(t\) is not an \(r\)-th power in \(\mathbb F_p^\times\); hence \(\alpha\) is not an \(r\)-th power in \(K\). This covers every prime divisor of \(2k\), and \(4\nmid 2k\). The binomial irreducibility criterion therefore gives \(X^{2k}-\alpha\) irreducible over \(K\), and Capelli’s lemma gives \(E(x^{2k})\) irreducible over \(\mathbb Q\). The scalar \(2\) is a unit there.
