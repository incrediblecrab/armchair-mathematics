REPORT:

**Neither orientation can be a counterexample.** For every admissible \(k,s,p,q\), put \(t=p+q\) and \(K=k+3s\). The exact bounds are
\[
\lambda_2+1\ \le\ \sqrt{K^2-4st}\ <\ K-\frac{2st}{K}\ \le\ R_*.
\]
Thus the rational screen always misses, and the eigenvalue fallback cannot yield a counterexample either. This rules out the proposed family, not a counterexample to #643 elsewhere.

**Spectral certificate.** Split \(A+I\) under side exchange into even and odd \(K\times K\) blocks \(E,O\), and let \(J_K\) be the all-ones matrix. In \(E\), exactly \(st\) unordered \(B,X\) pairs have entry zero and \(st\) have entry two; all other entries are one. Switching exchanges the zeros and twos. In \(O\), those same pairs have entry zero and all other entries have absolute value one. Counting both symmetric positions gives
\[
\|E-J_K\|_F^2=4st,\qquad \|O\|_F^2=K^2-4st.
\]
On \(\mathbf1^\perp\), \(J_K\) vanishes, so \(\lambda_2(E)\le 2\sqrt{st}\). Also \(\lambda_1(O)\le\sqrt{K^2-4st}\). Since \(K^2\ge12sk>8st\), the latter bound is larger and bounds the second eigenvalue of \(A+I\). It is strictly below \(K-2st/K\), as squaring gives a difference of \((2st/K)^2>0\).

**Randić certificate.** All \(B\)-vertices have degree \(D=K-1\). The three \(X\)-degrees \(d_i\) differ from \(D\) by \((-t,p,q)\) originally and \((t,-p,-q)\) after switching. Set \(u_i=d_i^{-1/2}-D^{-1/2}\). Counting edges in the identity \(K-R=\tfrac12\sum_{vw\in E(G)}(d_v^{-1/2}-d_w^{-1/2})^2\) gives
\[
K-R=s\sum_i(d_i+1)u_i^2-s^2\Bigl(\sum_i u_i\Bigr)^2.
\]
Here \((d_i+1)u_i^2=(1+1/d_i)(1-\sqrt{d_i/D})^2\), with \(d_i\ge3\). For \(0\le x\le1\), \((1-\sqrt{1-x})^2\le x\) and \((1-\sqrt{1+x})^2\le x/4\). The positive and negative degree shifts each total \(t\) in magnitude, so in **both** orientations
\[
K-R\le \frac43s\left(\frac{t}{D}+\frac{t}{4D}\right)
=\frac{5st}{3D}\le\frac{2st}{K},
\]
where the last step uses \(K\ge6\).

The exact sweep covered **17,773 parameter tuples**, including all \(K\le42\) up to exchanging \(p,q\). Every case had **one even and zero odd adjacency roots above \(R_*-1\)**. The original orientation attained \(R_*\) in 17,769 cases. The switched orientation won only at \((k,s,p,q)=(k,3,1,k-2)\) for \(k=10^3,10^5,10^8\), and at \((10^8,10^5,1,10^8-2)\). The gap can be small: at \((10^8,1,1,1)\), exact interval arithmetic enclosed \(R_*-\lambda_2-1\) between \(798/10^{10}\) and \(800/10^{10}\).
