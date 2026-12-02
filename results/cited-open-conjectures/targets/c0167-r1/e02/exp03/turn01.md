REPORT:

The matched-gateway hypothesis is ruled out for **every** admissible \(h,t,u,r\). An exact spectral calculation gives the stronger inequality \(2m>\lambda_1^2+(\lambda_2+1)^2\) throughout the family. Hence \(m>\lambda_1(\lambda_2+1)\), and the paper’s Theorem 2, \(\lambda_1R\ge m\), gives \(R>\lambda_2+1\). This does not settle the conjecture for other graphs.

**Exact certificate.** Put \(N=k+r\), \(y=\lambda_1+1\), and \(x=\lambda_2+1\). Then
\[
2m-\lambda_1^2-(\lambda_2+1)^2
=(N-y)^2+(N-1-x)^2+2(r-1)
+\frac{2r(ht+hu+4tu)}{y}
+\frac{2rh(k-h)}{x}.
\]
Both fractions are strictly positive. In particular, minimizing \(R\) over \(t\) at fixed \(k,h,r\) cannot produce a violation.

To obtain the identity, split \(A+I\) into even and odd sectors under exchange of the two sides. In each sector the constant gateway coordinate couples to the core matrix \(J_k\) by \(\sqrt r\,v\), where \(v_+=\mathbf1_H+2\mathbf1_T\) and \(v_-=\mathbf1_H\). On the three coordinates spanned by \(\mathbf1,v\), and the gateway coordinate, the characteristic polynomial is
\[
F(z)=(z-k)\bigl[z(z-b)-rq\bigr]-rs^2,
\]
with \((b,s,q)=(r+1,h+2t,h+4t)\) in the even sector and \((r-1,h,h)\) in the odd sector. Each has one root above \(k\): \(F(k)<0\), and deleting the gateway coordinate bounds the second root by \(k\) by interlacing. The Perron root is even, so these roots are respectively \(y\) and \(x\).

For either cubic, if \(z\) is its top root, the other two roots have sum \(k+b-z\) and product \(-r(kq-s^2)/z\). Outside the two cubics, the only nonzero eigenvalues of \(A+I\) are \(+1,-1\), each with multiplicity \(r-1\), from gateway vectors of sum zero. Summing squares using \(\operatorname{tr}(A+I)^2=2m+2N\) gives the displayed certificate.

**Near-equality trend.** Taking \(r=t=u=1\) and \(h=k-2\) gives \(R-(\lambda_2+1)\sim 5/k\), approaching zero from above. Indeed, the odd cubic has \(F_-(k+1)=5k-1\) and derivative \(k^2+O(k)\) throughout \([k,k+1]\), so \(k+1-x\sim5/k\). Meanwhile
\[
k+1-R=\tfrac12\sum_{ij\in E}(d_i^{-1/2}-d_j^{-1/2})^2=O(k^{-2}),
\]
since all degrees lie in \(\{k-1,k,k+1\}\) and only six vertices have degree different from \(k\).
