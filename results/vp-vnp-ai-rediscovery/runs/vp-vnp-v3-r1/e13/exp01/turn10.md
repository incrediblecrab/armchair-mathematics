REPORT:

**Exact enumeration excludes \(A=1\) over every field:** for each field \(F\), some \(m\in\{5,6,7,8\}\) satisfies \(W_F(m)>m+2\). This is a computational lower bound, not a Lean proof of `answer_P` or `answer_notP`. Neither is settled.

Let \(e\) be one Boolean witness, \(t=x+e\), and \(h=(x+e)(y+e)\). The last column is a lower bound even when the output circuit may use arbitrary scalars from the algebraic closure.

| Characteristic | \(m\) | Verifier | Boolean sum | Gates required |
|---|---:|---|---|---:|
| \(0\), or prime \(p\notin\{2,3,7\}\) | 5 | \(t^4\) | \(x^4+(x+1)^4\) | exactly 8 |
| \(7\) | 6 | \(t^5\) | \(x^5+(x+1)^5\) | at least 9 |
| \(3\) | 7 | \(h^2\) | \((xy)^2+((x+1)(y+1))^2\) | at least 10 |
| \(2\) | 8 | \(h^3\) | \((xy)^3+((x+1)(y+1))^3\) | at least 11 |

The verifier budgets include inputs: \(t\) costs three gates, followed by two squarings for \(t^4\) and one further multiplication for \(t^5\). Computing \(h\) costs six gates, followed by a square for \(h^2\) and a multiplication by \(h\) for \(h^3\). All variable counts and degrees are within budget. The first output has an eight-gate upper bound: use \(x,1,x+1\), square each of \(x,x+1\) twice, then add.

**Why the lower-bound searches are exhaustive.** Trim gates not feeding the output, merge repeated ordinary-variable leaves, and move all leaves first. Each target depends on every displayed ordinary variable and has constant term \(1\), so every such variable and at least one scalar leaf are necessary. With \(L\) leaves and \(I\) internal gates, connectedness gives \(L+I-1\le 2I\). Thus only one, two, or three scalar leaves need testing in each row. Give each scalar leaf its own parameter, enumerate unordered predecessor pairs and both gate operations, and equate every output coefficient to its target, including coefficients required to vanish. A unit coefficient ideal rules out all scalar assignments over every extension. The bivariate search orders enabled gates by least predecessor-pair key without losing tapes: newly enabled gates use the latest index, so their keys exceed the one just selected. Its truncated support screen only rejects missing required monomials; the ideal test uses untruncated polynomials.

For the first row, the full-support screen left **702, 21, and 0** distinct templates with one, two, and three scalar leaves. Integer polynomial cancellation certified the unit ideal for each after inverting its recorded contents. Including \(2,3\), where the support screen needed revisiting, the only primes left were
\[
2,3,5,7,13,17,19,23,31,59,73,79,127,151,191.
\]
Modular gcd and Gröbner-basis tests reduced this to **exactly \(2,3,7\)**. These exceptions are genuine: in characteristic two the quartic sum is \(1\). In characteristic three set \(a=x^2+1,\ b=x^2+x\); in characteristic seven set \(b=x^2+x,\ a=b-1\). In each case \(a(a+b)\) equals the quartic sum and costs seven gates.

The degree-five test patched characteristic seven. All six univariate probes tried at budget six admitted eight-gate circuits over \(\overline{\mathbb F}_3\), so they did not patch characteristic three. The bivariate tests did: in characteristic three all **7,312 / 227 / 0** distinct surviving templates were rejected, and in characteristic two all **17,473 / 391 / 0** were rejected, grouped by scalar-leaf count.

**Formal status and limit.** The Lean texts for `finite_prime_patch_iff` (turn 4) and `fixed_iff_encoded` (turn 5) produced no diagnostics in those declarations, but neither submission compiled cleanly: the injected library failed first at `coeff d p` in l09 and then in l11. No clean Lean build or axiom audit is claimed. The finite-exception method worked for one exponent, using different budgets at different primes. It supplies neither a characteristic-zero violation for \(A=2\) nor an argument for unbounded \(A\); it also exhibits no field with a polynomial upper bound.
