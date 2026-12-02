REPORT:

**Neither pair is a counterexample.** For \((n,m)=(3991,7982)\) and \((3997,7994)\), the original sum has no cyclotomic factors and is irreducible in \(\mathbb Q[x]\), of degree \(3672\) and \(3420\), respectively. This rules out the proposed hypothesis for both bases, not Nicol’s conjecture in general.

Write \(E_u(Y)=\sum_j [x^{2j}]\Phi_u(x)\,Y^j\), so the sum is \(2E_u(x^2)\). The exact modular certificates for the bases are:

| \(u\) | \(\deg E_u\) | Squarefree reduction | Resultant orders tested | Proper factor subsets remaining |
|---|---:|---|---|---|
| \(13\cdot307=3991\) | 1836 | 16 factors mod 43 | \(3,9,17\) | \(65534\to1582\to40\to0\) |
| \(7\cdot571=3997\) | 1710 | 16 factors mod 31 | \(3,5\) | \(5294\to176\to0\) |

For \(3997\), the starting count of \(5294\) uses the squarefree mod-2 factor degrees \(18,20,20,46,55,55,646,850\): a rational factor’s degree must be a subset sum of these. In both rows, \(E_u\equiv1\bmod (Y^{(q-1)/2}-1)\) was checked exactly. Thus for each tested \(d\), the resultants of \(\Phi_d\) with complementary monic integral factors are positive integers with product \(1\). Each must reduce to \(1\) at the sieve prime. No proper subset passed, proving both bases irreducible without Hensel lifting.

**Stripping and square substitution were checked separately.** For each base, the exact sum of \(\lvert E_u(\zeta)\rvert^2\) over primitive \(d\)-th roots was positive for every \(1\le d\le5\deg E_u\), covering every order with \(\varphi(d)\le\deg E_u\). Thus no cyclotomic factor was removed; none can appear after substitution either, since the square of a root of unity is a root of unity.

Finally, a split of either irreducible base under \(Y=x^2\) would require \(E_u(x)E_u(-x)\equiv E_u(x^2)\pmod4\). The first coefficient violating this congruence in the left side minus the right side was **\(-2\) at \(x^{154}\)** for \(3991\), and **\(-2\) at \(x^4\)** for \(3997\). The scalar \(2\) is a unit in \(\mathbb Q[x]\). Together with the 568 cases in the research log, this closes all 570 tested bases \(5\le p<q,\ pq\le4000\).
