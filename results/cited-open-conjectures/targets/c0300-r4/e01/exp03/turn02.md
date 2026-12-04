REPORT:

**No counterexample occurs within two switches of \(G(7,2)\).** Exactly two nonisomorphic planar triangle-free graphs were reached, both at depth two. Both have \(\alpha=6\) and exact \(\chi_f=5/2\), below \(8/3\) by \(1/6\).

| Minimum switch depth | New isomorphism classes | Triangle-free | Planar and triangle-free |
|---:|---:|---:|---:|
| 1 | 16 | 8 | 0 |
| 2 | 254 | 61 | 2 |

The search retained all depth-one classes as intermediates. Each planar optimum was certified by matching rational vertex weights and fractional colorings. Checking all 16,384 subsets of the nonplanar seed gave \(\alpha=5\); its exact \(\chi_f=14/5\) is a control, not a planar obstruction.

**Certificate for one maximizer.** Label \(a_i=i\) and \(b_i=7+i\). Replace edges `(0,1),(7,12)` with `(0,12),(1,7)`, then replace `(0,7),(8,13)` with `(0,8),(7,13)`. The cycle \(4,5,6,13,11,4\) gives a lower bound: unit weights on its five vertices have total weight 5, but every independent set has weight at most 2. For the matching upper bound, choose uniformly from these five independent sets:
\[
\{0,2,5,7,10,11\},\quad
\{2,4,6,7,8,12\},\quad
\{3,6,7,8,11,12\},\quad
\{0,1,3,5,9,13\},\quad
\{0,1,4,9,10,13\}.
\]
Every vertex occurs at least twice, so its inclusion probability is at least \(2/5\). This proves \(\chi_f=5/2\) directly from the definition. The two-switch hypothesis is ruled out; the general fractional conjecture is not settled by this search.
