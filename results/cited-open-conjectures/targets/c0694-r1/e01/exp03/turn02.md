REPORT:

No counterexample: the marked-orbit system \(Mx=\mathbf1\) is infeasible in both degrees. Two odd permutations give an exact certificate. Mark points \(1,2\), and let \(O\) be the \(A_{n-2}\)-conjugacy orbit of \((1\,2)(3\,4)(5\,6)(7\,8)\).

| \(n\) | Odd rows × even columns | Nonzero coefficients in the row of \(g=(3\,4)(5\,6)(7\,8)\) | Coefficient of \(O\) in the row of \(h=(1\,2)(3\,4)(5\,6)\) |
|---:|---:|---|---:|
| 21 | \(8598\times8598\) | \(1,3,6,6,12,13,13,78,78\) | 105 |
| 25 | \(25362\times25362\) | \(1,3,6,6,12,17,17,102,136\) | 171 |

In the \(g\)-row, the **only** coefficient equal to one is in column \(O\), reached by \(t=(1\,2)\). Thus exact coverage forces \(x_O=1\). But in the \(h\)-row, **every** transposition on \(\{7,\ldots,n\}\) sends \(h\) into \(O\). These products all lie in the same alternating orbit: if a relabeling is odd, composing it with the unmarked swap \((3\,4)\) at the representative corrects its parity without changing the conjugate. The coefficient is therefore \(\binom{n-6}{2}\), forcing \(x_O=0\).

This contradiction rules out the proposed relabeling symmetry in both degrees; the orbit computation alone does not settle the unrestricted conjecture.
