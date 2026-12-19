REPORT:

**The \(n=25\) moment-triple hypothesis is ruled out.** Ten explicit odd permutations and their symmetry images force \(X(0,0,0)=1/300\), which is impossible for a binary selector. This gives no counterexample to the conjecture and does not decide unrestricted tiling of \(S_{25}\).

**Certificate.** Work in \(F=\mathbb F_5[z]/(z^2-2)\), label \(a+bz\) by \(a+5b\), and put \(u=2+z\). Use the following symmetries of the odd-row equations:
- \(g(x)\mapsto g(x-b)\) for \(b=1,z\);
- \(g(x)\mapsto c\,g(x/a)\) for \((a,c)=(u,u),(1,u^2)\);
- \(g(x)\mapsto g(x^5)^5\).

These preserve permutation parity and permute transposition neighbors. On moment triples \((i,j,k)\), translation acts by \((i,j+2bi,k+3bj+3b^2i)\), scaling multiplies moment \(M_e\) by \(ca^e\), and Frobenius raises each coordinate to the fifth power. Thus averaging any hypothetical selector over this finite group gives a rational solution \(y\) constant on moment orbits. **No symmetry of the original selector is assumed.** The zero triple is fixed, so its average is still its original bit.

Encode triples by \(i+25j+625k\) using the field labels. The ten orbits, ordered by least encoded member, have representatives
\[
0,\ 1,\ 5,\ 25,\ 26,\ 30,\ 625,\ 630,\ 659,\ 3125.
\]
Use these ten seed rows, in order: \(g(x)=zx\), the transposition \((1\,2)\), and the cycles \((1\,2\,3\,q)\) for integer labels \(q=4,\ldots,11\). For each row and each \(a<b\), swap the entries \(g(a),g(b)\), compute the three moments of the resulting permutation, and increment the corresponding orbit column of \(B\). This computes \(M((a\,b)g)\) in the paper’s product convention.

The resulting \(10\times10\) integer matrix has **\(\det B\equiv4\pmod7\)**. Every row sums to \(300\), so \(By=\mathbf1\) has the unique rational solution \(y=\mathbf1/300\). Its zero-orbit entry contradicts \(X(0,0,0)\in\{0,1\}\). The obstruction is therefore to **exact coverage**, even though all 300 neighbor triples in each seed row are distinct.
