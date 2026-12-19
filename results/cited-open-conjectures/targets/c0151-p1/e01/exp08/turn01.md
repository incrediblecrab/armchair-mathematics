REPORT:

**The cyclic Steiner branch is ruled out.** Inequality (3) holds strictly for every block-disjointness graph in the proposed family with integers \(h,b\ge2\). The certificate does not require cyclicity, a choice of starters, or an exact maximum packing. It does not settle (3) for arbitrary graphs.

Let \(p=hb(b-1)+1\). In a Steiner \(2\!-\!(p,b,1)\) design, each point lies in \(hb\) blocks, so there are \(n=hp\) blocks. For the point-by-block incidence matrix \(N\), the Steiner property gives
\[
NN^\top=(hb-1)I_p+J_p,\qquad A=J_n+(b-1)I_n-N^\top N.
\]
Thus \(A\) has eigenvalue \(k=(h-1)(p-b)\) on the all-ones vector, \(-b(h-1)\) with multiplicity \(p-1\), and \(b-1\) on the \((n-p)\)-dimensional kernel of \(N\). Counting only positive eigenvalues gives
\[
s^+=k^2+T,\qquad T=(n-p)(b-1)^2.
\]

Each block's meeting neighborhood, including itself, has size \(D=n-k\). Two disjoint blocks have exactly \(b^2\) common meeting blocks: each cross-pair of points determines one, and no such block can contain two points of either original block. A maximum packing has \(\omega\) blocks and its meeting neighborhoods cover all \(n\) blocks. After the first neighborhood, each adds at most \(D-b^2\) blocks. Consequently
\[
n\le\omega(D-b^2)+b^2
\quad\Longrightarrow\quad
n(1-1/\omega)\ge\frac{nk}{n-b^2}.
\]

The exact spectral comparison follows from \(p-b=(b-1)(hb-1)\):
\[
\frac{nT}{k^2}=\frac{h}{h-1}\left(\frac{p}{hb-1}\right)^2\le 2b^2,
\]
since \(b(hb-1)-p=(h-1)b-1>0\). Hence \(\sqrt{s^+}\le k+T/(2k)\le k(1+b^2/n)\). Subtracting gives a **strict gap certificate**:
\[
n(1-1/\omega)-\sqrt{s^+}
\ \ge\ \frac{nk}{n-b^2}-k(1+b^2/n)
\ =\ \frac{k b^4}{n(n-b^2)}>0.
\]

For the **155-vertex seed**, \((h,b,p)=(5,3,31)\), so \(k=112\), \(D=43\), and \(s^+=112^2+124\cdot2^2=13040\). The covering bound gives \(\omega\ge\lceil146/34\rceil=5\). Thus the squared right-hand side of (3) exceeds \(s^+\) by at least \(124^2-13040=\mathbf{2336}\).
