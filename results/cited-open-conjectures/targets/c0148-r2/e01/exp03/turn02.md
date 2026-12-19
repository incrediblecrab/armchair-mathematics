REPORT:

**No counterexample occurs in the proposed boundary ranges.** For both inputs, every tested Schur coefficient is nonnegative for **every integer** \(h=-k>A\), not just for sampled values of \(h\).

| Input \(\mu\) | Range of \(h\) | Degrees tested | Nonzero boundary polynomials | Identically zero boundary polynomials |
|---|---:|---|---:|---:|
| \((4,3,1)\) | \(h\ge10\) | \(d=hv+s,\ 1\le v\le13,\ 0\le s\le9\) | 1,683 | 137 |
| \((3,3,2)\) | \(h\ge8\) | \(d=hv+s,\ 1\le v\le15,\ 0\le s\le7\) | 1,120 | 80 |

I computed \(\widetilde H_\mu\) from the filling formula (2.3), applied \(p_m\mapsto(u^m-1)p_m\), and extracted all 22 Schur targets by symmetric-group characters. Respectively 8 and 12 targets vanished identically and are excluded from the table.

The exact sign certificate is that **all 2,803 nonzero boundary polynomials have nonnegative forward differences of orders 0 through 7 at \(h=A+1\)**. For fixed \((\lambda,v,s)\), the contributing numerator terms are fixed when \(h>A\), so the coefficient \(P(h)\) has degree at most 7. Its Newton expansion
\[
P(h)=\sum_{r=0}^{7}\Delta^rP(A+1)\binom{h-A-1}{r}
\]
therefore certifies nonnegativity on the entire integer range. For example, for \(\mu=(4,3,1)\), \(\lambda=(3,2,2,1)\), and \(d=2h\), the eight differences are exactly
\[
(554148,\ 613440,\ 508204,\ 310981,\ 136582,\ 40767,\ 7412,\ 620).
\]

The large-\(\lvert k\rvert\) boundary search is thus **ruled out for these two inputs in the stated ranges**. The result supports Wilson’s conjecture but does not settle degrees between those ranges or other input shapes.
