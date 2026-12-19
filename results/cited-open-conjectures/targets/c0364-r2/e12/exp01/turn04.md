REPORT:

**The seed-subtraction hypothesis is false at minimum Horn margin 2, but the obstruction is not a counterexample to KTT.** Take
\[
\lambda=(25,23,21,20,11,10,1,0),\quad
\mu=(18,16,16,0,0,0,0,0),\quad
\nu=(28,26,25,23,21,19,10,9).
\]
Here \(p=2,\ q=16\), so both seed contents fit. The minimum over all 8,499 proper rigid Horn margins is exactly 2. A **single indexed inequality** blocks every placement: with one-based indices
\[
I=(1,2,3,5,7),\quad J=(1,4,5,6,7),\quad K=(3,4,5,6,8),
\]
the target margin is \(H(b)=\lambda_I+\mu_J-\nu_K=81+18-97=2\), where subscripts denote subset sums. Direct evaluation on the canonical seeds gives:

| Seed content | Placements | Tableaux per seed | \(H(a)=3\) | \(H(a)=4\) | \(H(a)=5\) | \(H(a)=6\) |
|---|---:|---:|---:|---:|---:|---:|
| \((3,1,1)\) | 56 | 6 | 1 | 15 | 30 | 10 |
| \((2,2,2)\) | 28 | 5 | 3 | 15 | 10 | 0 |

Thus every remainder has \(H(b-a)\le-1\). Noncanonical shapes do not rescue these contents. Enumerating their lattice words shows that, at any fixed consecutive pair, requiring a weak decrease or requiring a strict increase leaves at most three words. A repeated row forces the former; with singleton rows, a repeated column forces the latter. Hence a seed with at least four tableaux has distinct rows and columns. For its occupied row set \(S\), this forces \(\alpha_i-\alpha_{i+1}\ge1\) whenever \(i+1\in S\). It therefore differs from the canonical seed by \((\delta,0,\delta)\) for a partition \(\delta\), which can only increase this margin since \(I_t\le K_t\) for every \(t\).

The target’s **exact base LR coefficient is 61**, not three. Jacobi–Trudi on \(\mu\), counting the six horizontal-strip chains by Pieri, gives
\[
671218-651285-608738+572944+526668-510746=61.
\]

The unbounded integer search also gives a sharp positive result: **every boundary in this class with minimum margin at least 3 admits a proposed seed**. Requiring all compatible placements to fail was unsatisfiable at floor 3 in both \(q\ge2\) regimes (\(p=1\) and \(p\ge2\)), and already unsatisfiable at floor 2 for \(q=1\). Thus margin 2 is the only remaining obstruction to this subtraction argument above margin one. No coefficient-three survivor or counterexample to the stretching conjecture was found.
