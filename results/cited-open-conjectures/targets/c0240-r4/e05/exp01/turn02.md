REPORT:

No seven-point complement \(D\) in \(\mathbb Z/14\) or \(\mathbb Z/21\) admits 129 compatible holes. **The exact maximum is 128 for every \(D\)**, attained by all subsets of \(D\). The search covered all affine classes, including low-overlap and periodic cases, counting distinct witness blocks rather than shifts.

| \(n\) | Labelled \(D\) | Affine classes | Minimum-witness anchor orbits with ≥3 witnesses | Largest such anchor pool |
|---:|---:|---:|---:|---:|
| 14 | 3,432 | 47 | 391 | 120 |
| 21 | 116,280 | 497 | 2,714 | 97 |

The two-witness bound holds without a single-exchange assumption. Write \(W(X)\) for the distinct translates of \(D\) containing hole \(X\). If \(W(X)=\{A,A'\}\), then \(C=A\cap A'\) also has exactly those witnesses, since \(X\subseteq C\). Every compatible hole lies in \(A\) or \(A'\). Pair each hole \(P\cup U\) exclusive to \(A\) with \((C\setminus P)\cup f(U)\), where \(P\subseteq C\) and \(f\) bijects the nonempty subsets of \(A\setminus C\) with those of \(A'\setminus C\). Their union contains \(C\) but fits in neither witness, so the pair is incompatible. The shared holes plus one per pair give at most \(2^{|C|}+(128-2^{|C|})=128\).

A one-witness hole forces the whole family into one block. Otherwise, after the two-witness case, choose a hole \(X\) minimizing \(|W(X)|\ge3\). The computation counted every \(Y\) with \(W(Y)\cap W(X)\ne\varnothing\) and \(|W(Y)|\ge|W(X)|\). Even the largest counts, 120 and 97, fell below 129; no clique search was needed.

This rules out the proposed counterexample in both groups. The exact densities are \(2^{-7}\) and \(2^{-14}\), respectively, agreeing with \(2^{-|B|}\) without settling the general conjecture.
