REPORT: Neither `answer_notP` nor `answer_P` was proved. Lean verified `tradeFreeInducedWitness`: if no probability distribution on \(U\) annihilates every chosen parity-signed monomial moment, a threshold polynomial using those monomials agrees with parity on \(U\). Every edge internal to \(U\) is therefore sensitive.

Lean also verified `syndFractionalWitness`. For a finite exponent-two group \(A\), let \(f\) be the threshold of a sum of weighted characters. Sample a direction \(v\) from a distribution \(w\), and independently sample \(a\) uniformly from \(A\). Write \(\mu=\Pr[f(a)\ne f(a+v)]\) and \(q_j=\Pr[\text{character }j\text{ changes along }v]\). The theorem produces a multilinear polynomial of degree at most \(d\) on \(n\) bits with
\[
I\ge n\left(\mu-2^{-d}\sum_j(1+q_j)^n\right)
\]
whenever the parenthesis is positive. The sampled directions need not generate \(A\).

**Missing witness:** A concrete sufficient target is a sequence of tables with \(\mu^2/(qL)\to\infty\), where \(q=\max_j q_j>0\) and \(L=\log_2(2|J|/\mu)\). Indeed, taking \(n=\lceil L/q\rceil\) and \(d=\lceil L+n\log_2(1+q)\rceil\) makes the penalty at most \(\mu/2\) while \(d=O(L)\). The resulting \(I/(d\sqrt n)\) would be unbounded. This parameter choice is a paper deduction from the verified lemma; no family achieving it was found.
