REPORT:

The unequal residues \(r=(0,1,3,6)\) do **not** destroy the top harmonic line. For \(G(7,4)\) with one row, both tested residue blocks have exactly the classical nullity at formal \(q\). Neither is a counterexample.

| Degree | \(K\) | Formal rank of \((D_{q,7},D_{q,14})\) stack | Formal nullity | Classical nullity |
|---:|---:|---:|---:|---:|
| 45 | 5 | 53 | 3 | 3 |
| 52 | 6 | 83 | 1 | 1 |

**Exact certificate.** Index columns by weak compositions \(b\) of \(K\) in increasing lexicographic order, representing the divided-power monomials \(x^{[r+7b]}\). Index rows by \((s,a)\), first by \(s=1,2\), then lexicographically by weak compositions \(a\) of \(K-s\). Row \((s,a)\) has entry \(1+q(r_j+7a_j)\) in column \(a+s e_j\) for each \(j\), and zero elsewhere. At \(q=1\), the leading \(53\times53\) minor for \(K=5\) and the leading \(83\times83\) minor for \(K=6\) have determinants \(32541\) and \(60599\), respectively, modulo \(65537\). These certify the formal rank lower bounds.

For the matching upper bounds, exact rational elimination gave rank \(53\) at **every** integer \(q=1,\ldots,55\) for \(K=5\), and rank \(83\) at **every** integer \(q=1,\ldots,85\) for \(K=6\). Each order-\(h\) minor has degree at most \(h\) in \(q\). Thus every order-\(54\) minor in the first block and every order-\(84\) minor in the second vanishes identically. The classical comparison used \(q=0\) with all four orders \(s=1,2,3,4\), giving ranks \(53\) and \(83\).

This rules out the hypothesis in both specified degrees; it does not settle Conjecture 1.1 elsewhere.
