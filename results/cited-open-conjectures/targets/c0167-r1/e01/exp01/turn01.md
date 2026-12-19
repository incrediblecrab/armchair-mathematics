REPORT:
No counterexample exists in the matching family. For every fixed \(k\ge2\), the gap \(G(k,s)=R-(\lambda_2+1)\) is positive and **strictly increases with the matching size**. A single bridge is therefore the closest case, not just asymptotically but for every \(k\).

Label both cliques \(1,\ldots,k\) and join equal labels \(1,\ldots,s\). Matched vertices have degree \(k\); the rest have degree \(k-1\). Counting edges by endpoint degrees gives, with \(f=1/\sqrt{k-1}-1/\sqrt{k}\),
\[
R=\frac{s^2}{k}+\frac{2s(k-s)}{\sqrt{k(k-1)}}+
\frac{(k-s)(k-s-1)}{k-1}=k-s(k-s)f^2.
\]

Under clique exchange, \(A+I\) splits into \(J+P\) and \(J-P\), where \(J\) is all ones and \(P\) is the diagonal indicator of matched labels. Only one eigenvalue of \(J+P\) can exceed \(1\), since on \(\mathbf1^\perp\) its Rayleigh quotient is at most \(1\). The Perron root of \(J-P\) is at least \(k-1\) by the all-ones Rayleigh quotient, so it supplies \(\lambda_2+1\). Its matched/unmatched quotient has characteristic polynomial \(x^2-(k-1)x-(k-s)\) for \(s<k\); for \(s=k\) the root is \(k-1\). Thus in both cases the exact gap satisfies
\[
\frac{G(k,s)}s=
\frac{2}{k+1+\sqrt{(k+1)^2-4s}}-(k-s)f^2.
\]

The first term exceeds \(1/(k+1)\), while the quantity subtracted is at most
\[
(k-1)f^2=\frac{1}{k(\sqrt{k}+\sqrt{k-1})^2}<\frac1{k^2}<\frac1{k+1}.
\]
This certifies positivity. As \(s\) increases, the first term increases and the quantity subtracted decreases, proving strict monotonicity. The first term is also at most \(1/k\), so \(G(k,s)\sim s/k\) uniformly for \(1\le s\le k\). In particular the single-bridge gap tends to zero like \(1/k\), whereas a perfect matching gives gap exactly \(1\). The degenerate case \(k=s=1\) is \(K_2\), also with gap \(1\). This rules out the proposed family, not a counterexample elsewhere.
