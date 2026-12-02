REPORT:
**No counterexample.** The 34,230 descriptions yielded 34,117 nonisomorphic trees of orders 6–67. Every pair with the same order, minimum weight \(w\), and total minimizer count, but different numbers of **exactly-three-color** minimizers, had unequal stable coefficients by weight \(w+3\). This rules out the proposed trade in the specified family, not in trees generally.

| Minimizer count that differs | Pairs tied through \(w\) | Through \(w+1\) | Through \(w+2\) | Through \(w+3\) |
|---|---:|---:|---:|---:|
| Exactly three colors | 185,351 | 1,718 | 16 | 0 |
| At most three colors | 163,107 | 1,414 | 5 | 0 |

The \(w+3\) bound is sharp. Write \(T(\ell,s;G)\) for a top root with \(\ell\) leaves, \(s\) rooted cherries, and one \(B(a,b)\) for each entry of \(G\). The order-25 trees \(T(4,3;[(4,2)])\) and \(T(5,1;[(2,2),(3,1)])\) each have six minimizers of weight 10; respectively **four and six** use exactly three colors. Their stable coefficients at weights 10–12 agree at \(6,95,883\), but at weight 13 they are **6,152 and 6,154**. The order-35 control separated sooner: its unique weight-14 minimizers use four and three colors respectively, and its weight-15 counts are **76 and 27**.

The coefficients are integer counts from the root-color recurrence \(H_T(c)=q^c\prod_U\sum_{d\ne c}H_U(d)\), with \(U\) ranging over child branches. For weight \(k\), colors above \(k\) cannot contribute. Exactly-three counts used \([q^w](\operatorname{ps}_3-\operatorname{ps}_2)(X_T)\) at the unrestricted minimum: a minimizer cannot skip a smaller color. Independently, the full stable evaluations at \(q=3\) and \(q=243\) modulo \(998244353\) each separated every targeted pair.
