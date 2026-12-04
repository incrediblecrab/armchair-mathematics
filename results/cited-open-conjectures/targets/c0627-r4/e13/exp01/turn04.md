REPORT:

**The reserve-block hypothesis is false at all three weights.** Both mass lists admit assignments that avoid every nine- and 36-term completion tested by the filter. None is a counterexample to Conjecture 1.1: the filter tests unions of whole blocks, not all indexed subsequences of a length-68 sequence.

| \(W\) | Profiles after discarding \(0\in\Sigma_{12}\) | Survive all-2 list | Survive list ending in 3 |
|---:|---:|---:|---:|
| 10 | 1,285 (2,503) | 172 (535) | 456 (1,190) |
| 11 | 5,210 (8,891) | 45 (154) | 45 (154) |
| 12 | 20,341 (30,521) | 2 (3) | 84 (247) |

The main counts are weighted profiles up to affine equivalence. Parentheses count labeled choices of doubled points on one representative of each unweighted cap orbit. The twelve-token test discarded 407 weighted orbits at \(W=12\) and none at \(W=10,11\). The all-2 list is strongest at \(W=12\), but still leaves two orbits.

**Explicit survivors.** Encode \(x\in\mathbb F_3^4\) by \(x_0+3x_1+9x_2+27x_3\). Let \(B\) contain two copies each of \(0,1,3,9,27\). The entries below are the negative divided sums \(y_i\), in mass-list order. The lists have five blocks at \(W=10,11\) and four at \(W=12\); only the last mass changes.

| \(W\) | Token multiset \(P\) | \(y\), all masses 2 | \(y\), last mass 3 |
|---:|---|---|---|
| 10 | \(B\) | \((17,17,17,17,17)\) | \((17,17,17,17,8)\) |
| 11 | \(B\) with \(40\) appended | \((17,17,17,17,17)\) | \((17,17,17,17,17)\) |
| 12 | \(B\) with \(13,31\) appended | \((73,73,73,73)\) | \((2,2,2,8)\) |

For the census, I computed the exact token sumsets and backtracked over assignments, rejecting as soon as an assigned subset hit its forbidden layer. For the six displayed assignments, I independently enumerated all \(2^W\) indexed token subsets. Each had \(N_3^0(P)=N_{12}^0(P)=0\), and each gave the exact restricted completion count
\[
\sum_{\varnothing\ne I}
\left(N_{12-m_I}^{s_I}(P)+N_{3-m_I}^{s_I}(P)\right)=0,
\qquad m_I=\sum_{i\in I}m_i,\quad s_I=\sum_{i\in I}y_i,
\]
with infeasible layers counted as zero. This checks all 31 nonempty reserve subsets per assignment at \(W=10,11\), and all 15 at \(W=12\).
