REPORT:
**No counterexample exists in the one-shared-vertex family.** Its exact minimum gap is positive for every clique size \(k\). For \(k\ge6\), the unique minimizing attachment is \(a=b=1\), and its gap tends to zero from above. This rules out the hypothesis, not a counterexample elsewhere.

Deleting the shared vertex leaves \(2K_k\), whose two largest adjacency eigenvalues are both \(k-1\). Interlacing therefore forces \(\lambda_2=k-1\). For \(k\ge2\), put \(s=a+b\), \(y=\sqrt{s/k}\), \(x=1-\sqrt{1-1/k}\), and \(B=\binom a2+\binom b2\). The new edges contribute \(y\). Each touched clique endpoint multiplies its old edge weights by \(1-x\); expanding those factors gives the exact certificate
\[
\Delta=R-\lambda_2-1
=y-sx+\frac{Bx^2}{k-1}
=y\left(1-\frac{y}{1+\sqrt{1-1/k}}\right)+\frac{Bx^2}{k-1}>0.
\]
Indeed, \(y\le\sqrt2<1+1/\sqrt2\le1+\sqrt{1-1/k}\). For \(k=1\) the graph is \(P_3\), with gap \(\sqrt2-1\).

The exact minimum is
\[
\min_{a,b}\Delta=\min\left\{\underbrace{\sqrt{2/k}-2x}_{a=b=1},\ \underbrace{\sqrt2-1}_{a=b=k}\right\}.
\]
To see why no intermediate attachment wins, substitute \(B\ge s(s-2)/4\) into the gap. As a function of \(u=\sqrt{s}\), this lower bound has second derivative \(-2x+(3u^2-1)x^2/(k-1)<0\) for \(k\ge3\), since \(u^2\le2k\) and \(6kx<4\le2(k-1)\). Its minimum is at an endpoint, and both endpoints attain the bound. For \(k=2\), the sole intermediate total \(s=3\) gives \((\sqrt6+\sqrt2-3)/2>\sqrt2-1\).

The endpoints tie at \(k=2\); the full attachment wins for \(3\le k\le5\), and the sparse attachment wins for \(k\ge6\). More generally, whenever \(s=o(k)\), the exact formula gives \(\Delta\sim\sqrt{s/k}\), confirming the predicted sparse trend.
