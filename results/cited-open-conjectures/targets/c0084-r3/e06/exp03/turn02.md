REPORT: No counterexample exists in the proposed even-\(D_n\) family. For every allowed \(i,j\), if \(q_w(x)=0\), then \(q_w(z)=0\) for **every** \(x\le z\le w\), whether or not \(x,z\) are parabolic maxima. Thus these tops never require a neighbor to detect positivity. This settles the hypothesis, not §1.2 in general.

The exact computation built \(I_w\) from a reduced word by the subword criterion, using signed tails to index cosets of \(D_j\times S_{n-j}\). It counted all \(n(n-1)\) left reflections at each tail, including those fixing the tail. All 50 paths in ranks \(4,6,8,10\), and all scaling parameters \(2\le m\le12\), agreed with the classification below without a mismatch. At \(m=12\), for example, \(\ell(w)=638\); 364 tails were outside \(I_w\), and the counts inside at defects \(0,1,11,12\) were respectively \(2184,1092,1092,16068\). The maximum defect grows exactly as \(m\).

**Exact certificate for the whole family.** Let \(a\) count tail entries of magnitude at most \(i\), and let \(h\) count positive tail entries of magnitude greater than \(i\). Set \(P=a+2h\). Writing \(\lambda_d=\sum_{p>d}e_p\) and \(k=n-j\), we have \(P(x)=k+\langle\lambda_i,x\lambda_j\rangle\). Both weights are dominant for the convention with fork root \(e_1+e_2\) and chain roots \(e_{p+1}-e_p\). On an upward edge \(x\to s_\beta x\), both \(\beta\) and \(x^{-1}\beta\) are positive, so
\[
P(s_\beta x)-P(x)=-\langle\lambda_i,\beta\rangle\langle\lambda_j,x^{-1}\beta\rangle\le0.
\]
Since \(P(w)=1\), every vertex in \(I_w\) has \(P\ge1\). Conversely, if \(P(x)\ge1\), then \(g=w_0x\) sends some positive tail coordinate outside \(\{i+1,\ldots,n\}\). Tracking it through a reduced word from right to left forces crossings \(s_j,s_{j-1},\ldots,s_i\) in that order: even a coordinate ending negative must first reach magnitude at most \(i\), since sign changes occur only at the fork. Hence \(s_i\cdots s_j\le g\) by the subword criterion, giving \(x\le w\). Thus the excluded region is exactly \(P=0\).

For \(x\in I_w\), let \(R\) count reflections sending \(x\) outside. Since \(\ell(w)=n(n-1)-r\), the paper’s defect is exactly \(q_w(x)=r-R\).

| Tail outsiders \((a,h)\) | \(R\) | Reason |
|---|---:|---|
| \((1,0)\) | \(r\) | Each missing negative high value gives one signed swap. |
| \((0,1)\) | \(r-1\) | The outsider’s own negative would require a single-coordinate flip. |
| \((0,2)\) | \(1\) | Only the negated swap of the two outsiders repairs both. |
| All other cases inside \(I_w\) | \(0\) | No reflection repairs the tail. |

As \(r\ge2\), **\(q_w(x)=0\) exactly when \(P(x)=1\)**. Above such an \(x\), monotonicity gives \(P(z)\le1\), while membership in \(I_w\) gives \(P(z)\ge1\). This rules out a positive witness anywhere in \([x,w]\), not just at its literal reflection neighbors.
