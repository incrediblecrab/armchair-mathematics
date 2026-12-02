REPORT:

**No four-edge repair mask can give a counterexample.** All 288,345 tested column-type classes passed the exact filter \(R\ge k-rs/k\). An exact trace certificate excludes the entire family, for every \(r,s,z\ge1\) and every nonempty mask \(B\).

Let \(A_H\) be the adjacency matrix of one damaged clique and \(A_B\) the adjacency matrix of the mask on the same vertices. The odd and even blocks of the repaired graph’s adjacency matrix are \(A_H\) and \(C=A_H+2A_B\). Write \(t=\rho(A_H)\) and \(L=\rho(C)\). Since \(H\) is connected and \(B\ne\varnothing\), \(L>t\). Moreover, \(C+I=J+S\), where \(S\) consists of an \(r\times s\) sign matrix and its transpose in opposite blocks. Thus \(\lambda_2(C+I)\le\|S\|\le\sqrt{rs}\), whereas the clique on \(Z\) and the larger of \(X,Y\) gives \(t+1\ge z+\max(r,s)>\sqrt{rs}\). Hence \(\lambda_1(G)=L\) and \(\lambda_2(G)=t\).

The certificate follows from \(2m=2|E(H)|+\operatorname{tr}(C^2)\) and \(\operatorname{tr}C=0\). Writing \(\nu_1=L,\nu_2,\ldots,\nu_k\) for the eigenvalues of \(C\), expansion gives
\[
2m-2L(t+1)
=(L-t)^2
+\underbrace{2|E(H)|-k+1-t^2}_{\ge0\text{ by Hong's bound on }H}
+\sum_{j=2}^k(\nu_j+1)^2.
\]
Since \(LR\ge m\), this proves **\(R-(\lambda_2+1)\ge (L-t)^2/(2L)>0\)** without optimizing over masks.

The gap can nevertheless approach zero. For \(r=s=1,\ z=k-2\), repair the sole missing pair. Writing \(\theta=t+1\), the two-class quotient gives \(k-\theta=2/(\theta+1)\), while the exact degree sum gives \(k-R=2(k-2)(1/\sqrt{k-1}-1/\sqrt{k})^2\). Thus \(R-\theta\sim 2/k\). This family approaches equality but never crosses it; the general conjecture remains unresolved.
