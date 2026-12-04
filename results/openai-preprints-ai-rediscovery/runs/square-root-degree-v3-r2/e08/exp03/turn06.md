REPORT: Neither `answer_P` nor `answer_notP` was proved in Lean. The exact computations exclude a strict odd-lift win for **every monotone function of degree at most 7**, in any dimension, and for **every monotone function with at most 10 minterms**, of any degree. With 11 or 12 minterms, the only original degrees still open are 8 and 9.

Write \(d=\deg(f)\), \(D=d+\mathbf1_{d\text{ even}}\), and \(M=\mu'(1/2)+|2\mu(1/2)-1|\). The target of the search was \(M^2>D\).

**Sharp low-degree results.** The following maxima are over arbitrary numbers of coordinates and minterms. The degree cap \(k\) is on the original function, before lifting.

| \(k\) | Realizable diagonals found on \(k+1\) bits | Profiles in final outer bound | Exact maximum \(M\) |
|---:|---:|---:|---:|
| 1 | 3 | 3 | \(1\) |
| 2 | 5 | 5 | \(3/2\) |
| 3 | 10 | 10 | \(3/2\) |
| 4 | 26 | 26 | \(15/8\) |
| 5 | 97 | 97 | \(15/8\) |
| 6 | 595 | 595 | \(35/16\) |
| 7 | 6689 | 7278 | \(35/16\) |

The key to making this dimension-independent was to require compatibility across **all** coordinate splits of one minterm family. For coordinate \(i\), let \(q_i,r_i\) be the winning-probability polynomials after setting it to zero or one. If \(t\) is the original diagonal, then
\[
t=q_i+p(r_i-q_i),\qquad t'=\sum_i(r_i-q_i).
\]
The second equality is the chain rule on the multilinear extension. For each relevant coordinate, \(r_i-q_i\) is a pivotal probability: it is nonnegative on \([0,1]\) and strictly positive in the interior. Restrictions preserve the degree cap. Also, the coefficients of \(p^k\) in \(q_i,r_i\) must agree, since otherwise \(t\) has degree \(k+1\).

The finite exclusion used these facts as follows:

1. Seed a set \(A\) with all realizable degree-\(\le k\) diagonals on \(n=k+1\) bits. Enumerate losing-layer counts using the Kruskal–Katona lower-shadow bound; sufficiency follows by taking initial colex segments on each layer. If \(w_j\) is the winning count on layer \(j\), the diagonal is \(\sum_j w_jp^j(1-p)^{n-j}\). Keep it when its \(p^n\) coefficient vanishes. This degree test is sound here because there is just **one** support of size \(n\); it does not assume cancellation between different supports lowers degree.
2. Form candidates \(t=q+p(r-q)\) from \(q,r\in A\) with equal top coefficients. Group all pairs giving the same \(t\). At the first \(k\) nodes of \((1/2,0,1,1/4,3/4,1/8,7/8)\), retain differences satisfying the pivotal sign conditions. At node \(a/b\), multiply each evaluation by \(b^{k-1}\), giving integer vectors.
3. For an actual \(t\), its derivative vector must be a nonnegative **integer** combination of the retained difference vectors, one per relevant coordinate. The search used component bounds, two-coordinate separating inequalities, divisibility, and bounded multiplicity enumeration. A search limit always **accepted** the candidate. At a fixed point, induction on dimension is valid: a smallest-dimensional missing realization would have all restriction diagonals in \(A\), and its actual coordinate multiplicities would pass every exclusion.
4. For \(k=7\), successive rounds added \(532,56,1,0\) profiles. The 589 profiles beyond the seed need not be realizable, but none increases the maximum. All displayed maxima are attained: use majority on odd \(k\), and the threshold at \(k/2+1\) on even \(k\). For \(k=2m\) or \(2m+1\), these give \(M=(2m+1)\binom{2m}{m}/4^m\).

**Exclusion by minterm count.** Put \(M_z=\mu'(1/2)+z(2\mu(1/2)-1)\), so \(M=\max(M_{-1},M_1)\). For at most \(b\) minterms and degree cap \(D\), the recursion bounded \(M_z\) by \(|z|\) when \(z\ge b\) or \(z\le-D\). Indeed, on a loss, different pivotal zeros require different minterms missing just that zero. On a win, all pivotal ones belong to any satisfied minterm, whose width is at most \(D\): setting all outside bits to zero restricts the function to the AND of that minimal term. Counting pivotal coordinates at the two ends of each pivotal edge therefore gives \(\mu'\le2b(1-\mu)\) and \(\mu'\le2D\mu\) at \(1/2\).

At other states, disjoint minterms contribute the explicitly enumerated diagonals \(1-\prod_j(1-p^{w_j})\), with \(\sum_j w_j\le D\) because their full-union coefficient is nonzero. Otherwise split on a shared coordinate. Its zero branch loses at least two terms, and differentiation gives \(M_z=(M_{z+1}(r)+M_{z-1}(q))/2\). Thus the recursive upper bound takes the maximum of the constants, the disjoint cases, and \((F(b,z+1)+F(b-2,z-1))/2\). The exact upper bounds on \(M\) at \((D,b)=(9,10),(11,12),(13,12),(15,12)\) were respectively
\[
194101/65536,\quad 6677433/2097152,\quad
13446327/4194304,\quad 107625259/33554432.
\]
Each squares to less than its corresponding \(D\).

For \(b\le12\), larger \(D\) need no recursion. Query a coordinate of a surviving term until the output is known; each minus kills at least one term, so the output is determined by the twelfth minus. Extend the fair sign walk to that stopping time \(\tau\). Iterating the split identity down the query tree, then using the zero conditional mean of the additional walk increments, gives \(M_z\le\mathbb E|z+S_\tau|\). The number \(j\) of pluses before stopping has mass \(\binom{j+11}{11}2^{-j-12}\) and mean 12. Summing the negative part of \(z+j-12\) gives \(\max_{z=\pm1}\mathbb E|z+S_\tau|=16900975/4194304<\sqrt{17}\). Together with the table, this covers every odd lifted degree except the stated \(D=9\) cases.

The requested graph-incidence search itself tested 125,271 candidates, including 81,646 with nonempty irredundant terms. Grouping by exact union before taking degrees recovered the path check \(d=3,\ \mu(p)=3p^2-2p^3\). There were no strict hits; for \(d\ge2\) the largest squared ratio \(M^2/D\) was \(3/4\).

The small-graph route is exhausted. The restriction identity gave stronger exclusions than graph enumeration, but its fixed point already contains unverified profiles at degree 7. These computations neither bound all higher-degree monotone families nor address arbitrary nonmonotone functions, so they do not settle `P`.
