REPORT:

**The partition inequality is false, even for the strict sign partition of a \(\lambda_2\)-eigenvector. No counterexample to #643 emerged:** exact inertia rules out \(R<\lambda_2+1\) throughout the family below.

Start with unequal cliques \(K_{k+h}\) and \(K_k\), where \(k\ge4\) and \(1\le h\le k/2\). In the larger clique, turn \(h\) vertices into leaves by retaining only a matching from them to \(h\) distinct **hubs**. Join every hub to every vertex of the smaller clique. For the original partition,
\[
a=\binom{k}{2}+h,\qquad b=\binom{k}{2},\qquad c=hk,\qquad pq-c=k^2.
\]
Thus the proposed lower bound on \(R\) is exactly \(k\).

**Explicit failure:** take \(k=100,h=1\). Summing by edge type gives
\[
R=\frac{197}{2}+\frac{11+\sqrt{99}}{\sqrt{200}},
\qquad \frac{199}{2}<R<100.
\]
The upper bound follows from \(11+\sqrt{99}<21\) and \(21^2<450\). Hence all three partition tests pass strictly. But \(\lambda_2<197/2\), as certified below, so \(\lambda_2+1<R\).

**The partition failure grows.** Write \(\ell=k-h\). The degrees of the ordinary vertices in the first clique, the hubs, the second clique, and the leaves are \(k-1,2k,k+h-1,1\), respectively. The exact identity \(n/2-R=\tfrac12\sum_{uv\in E}(d_u^{-1/2}-d_v^{-1/2})^2\), retaining just the leaf–hub and first-clique ordinary–hub edges, gives
\[
\frac{k-R}{h}\ge
\frac{\ell}{2}\left(\frac1{\sqrt{k-1}}-\frac1{\sqrt{2k}}\right)^2
-\frac1{\sqrt{2k}}+\frac1{4k}.
\]
The first term exceeds \((1-1/\sqrt2)^2/4>1/64\). Consequently every such partition fails for \(k\ge2048\), and \(k-R>h/128\) for \(k\ge8192\).

**Exact inertia certificate.** Put \(s=k-1-h/2\). Eliminating the nonhubs from \(xI-A\) leaves the hub Schur complement
\[
S(x)=(x+1-1/x)I_h-
\left(1+\frac{\ell}{x-\ell+1}+\frac{k}{x-k+1}\right)J_h,
\]
where \(J_h\) is the all-ones matrix. At \(x=s\), the eliminated block has exactly one negative eigenvalue, from \(K_k\), and \(S(s)=(s+1-1/s)I_h+J_h\) is positive definite. Thus \(\lambda_2<s\). The eigenvalue of \(S(x)\) along the all-ones vector increases from \(-\infty\) to a positive value on \((\ell-1,s]\), while the other Schur eigenvalues stay positive. Its zero is therefore \(\lambda_2\); with hub coordinates set to \(1\), the other coordinates are \(h/(x-\ell+1)>0\), \(h/(x-k+1)<0\), and \(1/x>0\) on the first clique, second clique, and leaves, respectively. This verifies the claimed signs.

Finally, each of the \(2k-h\) ordinary clique vertices accounts for at least \(1/2\) of \(R\): split ordinary–ordinary edge weights equally and charge ordinary–hub edges entirely to the ordinary endpoint, using \(2k\le4d_{\rm ordinary}\). The leaf edges contribute another \(h/\sqrt{2k}\). Hence \(R\ge s+1+h/\sqrt{2k}\). **No rational \(t>R-1\) can have two positive eigenvalues of \(A-tI\)** in this family, even when the partition bound fails by an unbounded amount.
