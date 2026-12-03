REPORT:

**No odd graph \(KG(2d+1,d)\), \(d\ge2\), is a counterexample.** The score \(R_i=i^2/S_i(\theta_1)\) is strictly increasing over all distances \(1\le i\le d\), so \(i=d\) is the unique maximizer.

For the disjointness graph on the \(d\)-subsets of \([2d+1]\), take \(k=d+1\) and \(\theta_1=d-1\). Write \(S_i=S_i(\theta_1)\) and \(h_i=S_i-S_{i-1}\). With \(c_i=\lceil i/2\rceil\), the paper’s cosine recurrence (7) becomes
\[
(k-c_i)h_{i+1}-c_i h_i=k-2S_i\qquad(1\le i<d),\qquad S_0=0,\quad S_1=1.
\]
Its exact solution, verified by substitution at even and odd indices, is
\[
S_{2r}=\frac{r(d-r+1)}d+\frac{r(d-r)}{d-1},\qquad
S_{2r+1}=\frac{(r+1)(d-r)}d+\frac{r(d-r)}{d-1}.
\]
Thus \(h_i=(d+1-i)/d\) for odd \(i\), and \(h_i=(d+1-i)/(d-1)\) for even \(i\). All increments are positive, and their successive differences satisfy
\[
d(d-1)(h_i-h_{i+1})=
\begin{cases}
i-1,&i\text{ odd},\\
2d-i,&i\text{ even}.
\end{cases}
\]
Hence the average \(S_i/i\) is nonincreasing, while \(R_i=i/(S_i/i)\) is strictly increasing.

For example, in \(KG(11,5)\) the three eligible distances \(3,4,5\) give exact scores \(45/13,\ 160/31,\ 250/33\), respectively. The family therefore supports the conjecture but does not settle it for other distance-regular graphs.
