REPORT:

Neither `answer_P` nor `answer_notP` was proved. The charged-query bound with \(K=1\) is false: a balanced six-bit function of degree three has optimal expected charge \(29/8\), so any universal bound \(T(f)\le K\deg(f)\) requires **\(K\ge 29/24\)**. This is a lower bound on the proposed strategy constant, not a counterexample to \(P\).

**Exact computation.** Let \(T\) permit zero-singleton queries for free, and let \(R\) forbid them. A hexadecimal witness has bit \(j\) set exactly when its value at the binary expansion of \(j\) is \(-1\).

| Bits | Exact degree | Tables | Maximum \(T\); witness | Maximum \(R\); witness |
|---:|---:|---:|---|---|
| 5 | 0 | 2 | \(0\); `0x00000000` | \(0\); `0x00000000` |
| 5 | 1 | 10 | \(1\); `0xffff0000` | \(1\); `0xffff0000` |
| 5 | 2 | 540 | \(3/2\); `0x00ff0000` | \(5/2\); `0xf0ff000f` |
| 5 | 3 | 807,428 | \(13/4\); `0x15bf0257` | \(4\); `0x1ca71ac7` |
| 6 | 3 | 16,749,696 | \(29/8\); `0xe0ecea7f01a8c8f8` | \(19/4\); `0xf119677f01196770` |

Thus the largest five-bit \(T/\deg\) through degree three was \(13/12\). Among six-bit cubics, 768 tables attained the \(T\) maximum and 288,000 attained the \(R\) maximum; all these maximizers were balanced and depended on all six bits.

For exhaustiveness, write a table as two halves \(a,b\). Its unnormalized Walsh sums without and with the splitting coordinate are respectively \(W_a(S)+W_b(S)\) and \(W_a(S)-W_b(S)\). Hence the table has degree at most three exactly when both halves have degree at most three and their cubic Walsh sums agree. On four bits, 12,870 halves had zero quartic sum; their 769 cubic-profile buckets gave 807,980 ordered five-bit tables. For six bits, signed input permutations and output negation reduced the first half to 256 orbit representatives. Transforming both halves together preserves profile equality and both costs, so pairing each representative with **every** matching second half and weighting by the first orbit size gives exhaustive counts.

The cost computation minimized over the first query \(i\): its cost is \(\mathbf 1_{\widehat f(\{i\})\ne0}\) plus the mean of the two optimal child costs. If all singletons vanish, the optimum is zero. For \(R\), only nonzero-singleton first queries enter the minimum. Induction on the remaining coordinates makes these exact optima; multiplying costs by \(2^k\) on a \(k\)-bit cube made the computation integral.

**What the strategy proves.** At an internal node \(v\), let \(u_v\) be the queried singleton coefficient, \(m_v\) the restricted mean, and \(S_v\) the restricted singleton sum. The two child means are \(m_v\pm u_v\). Every other singleton coefficient is the average of its child values, and the queried singleton vanishes in both children. Consequently,
\[
S_v=u_v+\tfrac12(S_++S_-),\qquad
u_v^2=\tfrac12(m_+^2+m_-^2)-m_v^2.
\]
Weight by node reach probabilities \(p_v\) and sum. Child terms cancel against parent terms; leaf singleton sums are zero and Boolean leaf means have square at most one. Thus \(S(f)=\sum_v p_vu_v\) and \(\sum_v p_vu_v^2\le 1-(\mathbb Ef)^2\), with both sums over internal nodes. Cauchy–Schwarz on the nodes with \(u_v\ne0\) gives
\[
S(f)^2\le \left(\sum_{u_v\ne0}p_v\right)\left(\sum_vp_vu_v^2\right)
\le T(f)\bigl(1-(\mathbb Ef)^2\bigr)
\]
when applied to an optimal tree. This proves the proposed reduction mathematically.

**Why a direct degree induction fails.** On four signs, let \(g=x_1\) unless \(x_2=x_3=x_4\), in which case let \(g=x_2\). Its expansion, checked by those two cases, is
\[
4g=3x_1+x_2+x_3+x_4
-x_1x_2x_3-x_1x_2x_4-x_1x_3x_4+x_2x_3x_4.
\]
Every first query costs one. Whichever coordinate is queried, the cubic monomial omitting it survives unchanged in **both** children: no quartic term can contribute to its coefficient. Thus no coordinate satisfies \(\mathrm{fee}_i+K\,\mathbb E[\deg(\mathrm{child})]\le K\deg(g)\), for **any** \(K\). This rules out paying for each query by its immediate expected degree drop. It does not rule out paying for several queries together.

**Lean status.** The exact Lean text of the successfully elaborated prefix is Turn 5 from `def cqPin` through `theorem cqNonneg`, inclusive; in particular `cqCurrent` and `cqSum` establish the splitting identities used above. The full submission did not compile: `cqDual` used the nonexistent `linarith` configuration field `linearize`. In left-minus-right form its final inequality is the combination `hx / 2 + hy / 2 + hq - hs - hv / 2`, but that repair was not compiler-checked. Even with the reduction formalized, the substantive missing result is a uniform amortized bound on \(T/\deg\), or a different resolution of \(P\).
