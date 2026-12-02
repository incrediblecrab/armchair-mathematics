REPORT:

**Stanley’s conjecture is false in six variables.** Take \(\lambda=(10,8,6,4,2,0)\) and \(\mu=(6,6,6,4,4,4)\). Every adjacent gap of \(\lambda\) is exactly two, yet
\[
[s_\mu]P_\lambda(x_1,\ldots,x_6;-t)=t^8+2t^9+3t^{10}-t^{11}.
\]

**Exact certificate for the negative term.** Multiplying the stated symmetrization formula by the Vandermonde gives the alternation of \(x^\lambda\prod_{i<j}(x_i+t x_j)\). To obtain degree \(11\) in \(t\), choose \(x_i\) on exactly four of the fifteen pairs and \(t x_j\) on the rest. Enumerate those \(\binom{15}{4}=1365\) four-edge sets \(S\). Starting from the all-\(t x_j\) exponent vector, form
\[
b=(10,9,8,7,6,5)+\sum_{(i,j)\in S}(e_i-e_j).
\]
Keep \(S\) precisely when sorting \(b\) into decreasing order gives \(\mu+\delta=(11,10,9,6,5,4)\). Exactly **26** retained sets have even sorting permutation and **27** have odd sorting permutation. By the Schur alternant formula, \([t^{11}s_\mu]P_\lambda(x;-t)=26-27=-1\). Independently, the paper’s tableau weights (2.21)–(2.23) give \([s_\mu]P_\lambda(x;-4)=-458752\), agreeing with the displayed polynomial.

The near-rectangle search found negative terms in **8 of 60** height-three labels tested through \(n=10\), first at \(n=6\), and **5 of 39** height-two labels through \(n=12\), first at \(n=10\). The six-variable witness does not depend on allowing a trailing zero: adding one to every entry of both \(\lambda\) and \(\mu\) preserves the coefficient, since it multiplies both polynomials by \(x_1\cdots x_6\).
