REPORT:

Neither `answer_P` nor `answer_notP` was proved in Lean. The exact computations did settle the proposed search: **no mixture from the combined gate families has mean output \(p\) and mean gain \(>\sqrt d\), at any interior bias \(p\) or degree cap \(d\)**. At cap five the maximum is exactly \(17/8\), attained at \(p=1/2\) by the ten-bit gate alone.

The exclusion covers arbitrary mixtures, not just pairs or the sampled biases \(j/64\). Write \(q=q_g(p)\) and \(L=L_g(p)\). For each cap \(d\ge2\), the common separator for *every* gate of degree at most \(d\) was
\[
2p(1-p)L\ \le\ 2r p(1-p)+K(1-2p)(q-p),
\]
with these constants:

| Degree cap \(d\) | \(r\) | \(K\) |
|---|---:|---:|
| 2 | \(7/5\) | \(2\) |
| 3 | \(433/250\) | \(433/250\) |
| 4 | \(7/4\) | \(7/4\) |
| 5 | \(17/8\) | \(17/8\) |
| 6–9 | \(\sqrt d\) | \(\sqrt d\) |

Averaging the separator cancels the \(q-p\) term when the mean output is \(p\). Dividing by \(2p(1-p)>0\) gives mean gain at most \(r\le\sqrt d\). At caps zero and one the gates are constants or literals, so the bounds are immediate. No gate in the pool has degree above nine. The distinct slope \(K\) matters: at cap two the choice \(K=r=\sqrt2\) fails for some gates, but its failure does **not** give a winning mixture.

**Exhaustion and interval checks.**

1. For the ten-bit gate, the enumeration allowed every input reflection, output complement and pinning. Each triple was represented by its counts of positive free literals, negative free literals, pinned ones and pinned zeros. Cyclic rotation preserves the gate; complementing all ten wires complements its output, allowing the central wire to be normalized to positive free or pinned zero. The resulting profile counts by actual degree \(0,\ldots,5\) were \(2,2,12,109,505,1338\). At fair bias the unrestricted gate is balanced and has gain \(7/16+9(3/16)=17/8\), proving attainment of the cap-five bound.
2. All **807,980** labeled five-input tables of degree at most three were covered. Writing a table as \(g_0+x_5(g_1-g_0)\), the necessary and sufficient test is that both four-input cofactors have degree at most three and have identical cubic coefficients. For these tables and the pinned ten-bit gates, multilinear coefficients \(c_S\) give \(q(p)=\sum_S c_Sp^{|S|}\) and coordinate derivatives \(v_i(p)=\sum_{S\ni i}c_Sp^{|S|-1}\). The checks bounded \(L=\sum_i|v_i|\) **without assuming fixed derivative signs**: on each interval, every Bernstein coefficient of the separator’s right side dominated the sum of absolute corresponding coefficients of \(2p(1-p)v_i\). Nonnegativity of the Bernstein basis and the triangle inequality then prove the separator throughout the interval. Exact dyadic subdivision sufficed, with no unresolved cells. Reflection and output complementation cover the second half of the bias interval.
3. The grid search covered all **116,424** monotone upsets on \(3\times4\times5\), and all smaller block grids needed for pinnings: **169,975 tables on 28 sorted grids** in total. Forward differences in the three block counts gave actual degree. Every input reflection was covered by its number of reversed coordinates per block. After reflection each coordinate still has a fixed monotonicity direction, so if \(I_k\) counts pivotal edges from weight \(k\) to \(k+1\), then \(L(p)=\sum_k I_kp^k(1-p)^{n-1-k}\). This made the separator a single polynomial for the integer Bernstein checks. No case required the weaker fallback constants.

For the high-degree grid cases skipped by enumeration because degree equals the number \(m\) of relevant inputs, Bessel’s inequality on the normalized centered input bits gives \(p(1-p)\sum_i v_i^2\le q(1-q)\). Cauchy–Schwarz and AM–GM therefore give
\[
2p(1-p)L\le 2\sqrt{m\,p(1-p)q(1-q)}
\le\sqrt m\,[p(1-q)+(1-p)q],
\]
exactly the separator with \(K=r=\sqrt m\).

The fixed-bias mixture test is thus exhausted for this pool. These are exact computational exclusions, not Lean lemmas; they give no bound for gates outside the pool and do not decide \(P\).
