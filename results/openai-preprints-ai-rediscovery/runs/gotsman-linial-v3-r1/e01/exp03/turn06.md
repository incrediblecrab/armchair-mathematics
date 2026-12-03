REPORT:

Neither `answer_P` nor `answer_notP` was proved in Lean. The block search found an explicit quadratic beating the symmetric maximum for every odd \(n\ge5\), but its improvement factor is only \(1+(n-3)/(4n^2)\). Its normalized influence tends to \(\sqrt{2/\pi}\), not infinity.

**Exact family.** Write \(n=2s+3\), \(s\ge1\). Take a block of \(m=2s+1\) bits with Hamming weight \(r\), put \(t=r-s\), and denote the two remaining bits by \(a,b\in\{0,1\}\). Use threshold zero on
\[
q=7t^2-9t+4t(a+b)+1-2(a+b)-4ab.
\]
Substituting each bit as \((1+x_i)/2\) and reducing \(x_i^2=1\) preserves the cube values and gives a multilinear polynomial of degree at most two.

Let \(U\) count undirected cut edges, so \(I=2U/2^n\), and put \(B=\binom{2s+1}{s}\). At \(a+b=0,1,2\), respectively, the fiber polynomials are \(7t^2-9t+1,\ 7t^2-5t-1,\ 7t^2-t-7\). Their negative integer sets are \(\{1\},\{0\},\{0,1\}\). The gaps starting at \(t=-1,0,1\) contain \(sB,(s+1)B,sB\) long-block edges per fiber, since the gap at weight \(r\) contains \((m-r)\binom mr\) edges. Thus the four fibers contribute \((8s+3)B\). Each of the two singleton edges out of \(00\) crosses at both \(t=0,1\), and each of the two into \(11\) crosses only at \(t=1\), adding \(6B\). Hence \(U=(8s+9)B\).

A symmetric quadratic threshold crosses at most two weight gaps. The two heaviest have combined weight \(U_{\rm sym}=n\binom n{\lfloor n/2\rfloor}\), attained by isolating one central slice. Consequently
\[
U-U_{\rm sym}=\frac{s}{s+2}B,\qquad
\frac{U}{U_{\rm sym}}=1+\frac{n-3}{4n^2}.
\]
Stirling’s formula now gives \(I/(2\sqrt n)=U/(2^n\sqrt n)\to\sqrt{2/\pi}\).

**Finite search results** (undirected cuts, computational rather than Lean certificates):

- In the requested raw monomial coefficient box, the maxima were **16** for \(k=2\) and **78** for \(k=3\), giving ratios \(1/2\) and \(39/(32\sqrt6)\). Threshold-zero witnesses are \(r_1^2-r_1-r_1r_2\) and \(\sum_{i=1}^3(r_i^2-r_i)-r_1r_2-r_1r_3\). The sweep tested all 243 and 19,683 coefficient vectors, moving tied scores together.
- With centered weights \(z_i=r_i-1\) and ternary entries in \(z^\top A z+b^\top z\) for symmetric \(A\), the maxima for \(k=2,3,4,5\) were **24, 120, 560, 2520**. All are attained by \(-(\sum_i z_i)^2\) at threshold zero. For \(k=2,3\), the SAT check ruled out larger cuts even with unrestricted real quadratic coefficients in the block weights.
- For real quadratics also invariant under permuting the pairs, exact sign enumeration gave the symmetric maximum \(2k\binom{2k}{k}\) for every \(2\le k\le12\). For the odd-dimensional partitions \((n-2,1,1)\) and \((n-3,1,2)\), interval enumeration with exact-checked linear feasibility gave maxima **51, 250, 1155, 5166** for \(n=5,7,9,11\), respectively, in both partitions.

**Why exchangeable pairs cannot yield a disproof, even as \(k\) grows.** Their quadratic has the form \(AS^2+BS+CT+D\), where \(S=\sum_i z_i\) and \(T=\sum_i z_i^2\). Freeze the second bit of each pair. The first bits split into groups of sizes \(L,k-L\) according to their frozen partners. Holding everything outside one group fixed, both \(S\) and \(T\) are affine in that group’s Hamming weight. Its quadratic threshold therefore crosses at most two gaps: a small positive shift removes ties without changing labels, after which each crossing requires a distinct root.

One gap in \(h\) bits contributes at most \(\sqrt h\) to influence. Indeed, for the increasing \(\{\pm1\}\)-valued threshold \(g\) at that gap, conditioning on the other bits gives \(\Pr[i\text{ sensitive}]=\mathbb E[x_i g(x)]\) in sign coordinates. Summing and applying Cauchy–Schwarz gives \(I(g)\le\sqrt h\). The first bits thus contribute at most \(2(\sqrt L+\sqrt{k-L})\le2\sqrt{2k}\), and the same bound holds for the second bits. Hence \(I/(2\sqrt n)\le2\) throughout this subclass. The nonexchangeable growing-block case remains uncontrolled; none of the finite optima settles `Problem.P`.
