REPORT:

**Neither member of any switching pair in this family is a counterexample.** Put \(k=b+2a\), \(h=r+s\), and \(G=R-(\lambda_2+1)\). For both members, the exact bounds are
\[
\boxed{\frac{ah}{5k}<G\le (1+\sqrt2)\frac{ah}{k}.}
\]
Thus fixed \(a,r,s\) approach equality at order \(1/k\), but taking \(r+s=b\) with \(a=1\) keeps the gap bounded away from zero.

Exact integer-inertia and edge-sum computations gave positive gaps in all 14 tested pairs. At \(a=1,b=4096,r+s=b\), the seed had the smaller \(R\): its gap was in \([430030,430031]/10^6\) for the skew split \((1,4095)\), versus \([745724,745725]/10^6\) for the balanced split. Switching can lower \(R\): at \((a,b,r,s)=(3,32,1,31)\), the seed and switched gaps were respectively in \([2523751,2523752]/10^6\) and \([2520515,2520516]/10^6\).

**Spectral bound.** Write \(\theta=\lambda_2+1\). Restrict the Rayleigh quotient of \(A+I\) to vectors whose coordinates on \(X\) sum to zero. Projected off the constant vector on \(X\), the neighborhood columns of types \(12,13,14\) are mutually orthogonal and have squared norm \(a\); type \(34\) is the negative of type \(12\). Switching negates all these projected columns. Thus the squared norm of the restricted cross block is \(a\max(2b-h,r,s)=a(2b-h)\). The two diagonal blocks have norms \(2a\) and \(b\). By codimension-one min–max,
\[
\theta\le\lambda_{\max}
\begin{pmatrix}2a&\sqrt{a(2b-h)}\\ \sqrt{a(2b-h)}&b\end{pmatrix}
=\frac{k+\sqrt{k^2-4ah}}2<k-\frac{ah}{k}.
\]

**Randić bound.** Put \(D=k-1\). All outside degrees equal \(D\); the four \(X\)-cell degree deviations from \(D\) are \((0,-h,r,s)\), or their negatives after switching. No edge joins deviations of opposite signs. Centering \(d_v^{-1/2}\) at \(D^{-1/2}\) in the exact edge identity therefore gives
\[
k-R=\frac12\sum_{uv\in E}(d_u^{-1/2}-d_v^{-1/2})^2
\le\frac12\sum_v(\sqrt{d_v/D}-1)^2.
\]
For \(x=(d_v-D)/D\), the summand is at most \(|x|\) when \(x<0\), and at most \(x/5\) when \(0\le x\le1\), since \((\sqrt{1+x}-1)^2/x\le 3-2\sqrt2<1/5\) for \(0<x\le1\). Positive and negative degree deviations each have total magnitude \(ah\). Hence \(k-R\le 3ah/[5(k-1)]\). Combining this with the spectral bound and \(k\ge4\) gives \(G>ah/(5k)\).

For the upper bound, compress the seed’s \(A+I\) to the normalized indicators of \(L\cup X_1\cup X_2\) and \(B\cup X_3\cup X_4\). Relative to two disjoint \(K_k\)’s, exactly \(ah\) edges move from inside the first side to across the cut. The compression has diagonal \(k-2ah/k,k\) and off-diagonal \(ah/k\), so interlacing gives \(\theta\ge k-(1+\sqrt2)ah/k\). Switching preserves \(\theta\), and \(R\le k\) for either member. This rules out the entire proposed family, not the possibility of a counterexample elsewhere.
