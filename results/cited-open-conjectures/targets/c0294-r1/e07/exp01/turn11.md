REPORT: No counterexample. The exact cut and degree bounds prove the hypothesis for **every \(c\ge6\) and \(r\ge2\)**. In fact, for every \(2\le k\le r\), some \(k\)-per-class selection is strongly \(k\)-connected. Yeo’s connectivity criterion applies: a \(k\)-strong multipartite tournament whose largest part has size at most \(k\) is Hamiltonian. The selected parts have size exactly \(k\), so its Hamilton cycle is a \(k\)-balanced cycle in the original tournament.

**The decisive pair-selection calculation.** For \(c=6\), put \(S=\sum_v(d^+(v)-5)^2\). Conditional on selecting a root, its degree is a sum of independent classwise hypergeometrics with total mean \(5\) and variance at most \(5/2\). Thus \(\mathbb E S\le30\). The exact cut results are:

| Smaller end-component size after one deletion | Rounded degree-sum lower bound on \(S\) | Attainable minimum \(S\) |
|---:|---:|---:|
| 1 | 20 | 20 |
| 3 | 36 | 36 |
| 4 | 40 | 40 |
| 5 | 36 | 38 |

The attainable minima were computed over every class occupancy, fixing the directed cut and minimizing the squared score by integer min-cost flow. A minimizing orientation with both sides strongly connected was checked in each row. In particular, **36 is a valid common lower bound, but not the exact minimum at sizes 4 or 5**.

A singleton end forces an original semidegree at most one. Exact rooted Poisson-binomial tail maximization gives the union bound \(p\le24(1+10)/2^{10}=33/128\). If every selection failed, then
\[
\mathbb E S\ \ge\ 36-16p\ \ge\ 255/8\ >\ 30.
\]
This certifies that at least \(5/96\) of all pair selections are 2-strong. The requested replays also give strict contradictions:

| \(c\) | \(\mathbb E S\) upper bound | Singleton / nonsingleton cut bounds | \(p\) upper bound | All-fail lower bound on \(\mathbb E S\) |
|---:|---:|---:|---:|---:|
| 7 | 42 | 30 / 62 | \(91/1024\) | \(1893/32\) |
| 9 | 72 | 56 / 132 | \(153/16384\) | \(537765/4096\) |

**Larger \(k\).** Write \(n=ck\), \(m=(c-1)k\), and center the score at \(m/2\), so \(\mathbb E S\le A=nm/4\). After \(k-1\) deletions, a source end of size \(t\), with \(a_i\) vertices in class \(i\), has original indegree sum at most
\[
u=\binom t2+(k-1)t-\sum_i\binom{a_i}{2}.
\]
The sink calculation is identical with outdegrees. This gives **two** constraints from the same cut: a lower bound on \(S\) by distributing the fixed total score as evenly as possible on each side, and a root of semidegree at most \(\lfloor u/t\rfloor\). Charging successive score levels by their corresponding root tails was enough.

For \(6\le c\le15,\ 2\le k\le63\), **617 of 620** pairs passed with rational Chernoff bounds. The other three, \((6,2),(6,3),(6,4)\), passed with exact extremal root tails, with all-fail margins over \(A\) of \(15/8,\ 13995/4096,\ 54753/32768\). For \(c\ge16\) or \(k\ge64\) within \(c\ge6\), every cut of smaller end size \(t\ge4\) costs at least \(9A/8\): the bound \(t((c-3)k+3-t)^2/4\) attains its minimum at an endpoint of \(4\le t\le(m+1)/2\), and both endpoint inequalities were checked symbolically. Sizes 1 and 3 force semidegree at most \(k\), whose union probability is below \(1/9\). This covers the infinite ranges without extrapolation.

For **\(c=5\)**, the refined cut charges certified \(k\)-strong selections for all \(k\ge9\). For \(k=3,4,5,6,7,8\), the finite-\(r\) score test certified every \(r\) from \(k\) through \(8,10,15,18,24,27\), respectively. Beyond those intervals the test was inconclusive, not negative. The evidence supports Conjecture 1.2; the remaining five-class cases are not settled by this computation.
