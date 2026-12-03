REPORT:

**No counterexample: the entire \((4,3,3)\) block specialization has minimum coefficient valuation \(-10\), not \(-12\).** All 25 requested evaluations had valuation exactly \(-10\), so every \(5^{12}F\) residue was zero.

To check that the samples had not missed an excess, I computed the labelled first-KdV recursion modulo \(625\), retaining the binomial multiplicities of block splits. Write \(P(X,Y,Z)\) for the specialized ten-point polynomial, \(s=4X+3Y+3Z\), and
\[
W=2^9\,24^{23}\,55!\,s^2P.
\]
I evaluated \(W(1,Y,Z)\) on a grid of 79 distinct residues in \(\mathbb F_{125}\) per variable, lifting each index \(a+5b+25c=0,\ldots,78\) to \(a+b\alpha+c\alpha^2\). Of the 3,160 unordered pairs, **3,043** gave \(\nu_5(W)=3\) and **117** gave \(\nu_5(W)\ge4\). In particular, \(W(1,1,3)\equiv250\pmod{625}\).

Since \(W\) is homogeneous of degree 78, the grid determines every coefficient modulo \(125\): all Vandermonde differences are units. Thus every coefficient of \(W\) is divisible by \(125\), and the value \(250\bmod625\) shows that not all are divisible by \(625\). The scalar prefactor has valuation 13, and multiplication by \(s^2\) preserves minimum coefficient valuation because \(s\not\equiv0\pmod5\). Hence the minimum for \(P\) is exactly \(3-13=-10\).

This rules out the proposed block test as a way to detect excess. It does **not** rule out an individual ten-mark counterexample: identifying variables sums labelled coefficients, which can cancel modulo 5.
