I don’t know a pre-paper counterexample to #643. One part of the proposed search can be ruled out exactly: **every graph with sixteen degree-16 vertices and four degree-4 vertices satisfies the conjecture strictly**. There are at most 16 unlike-degree edges, so \(R=10-b/32\ge 19/2\). Meanwhile \(\lambda_1^2\ge \|A\mathbf1\|^2/20=208\), and \(\operatorname{tr}(A^2)=272\), so \(\lambda_2^2\le64\). Thus \(1+\lambda_2\le9<R\), regardless of the wiring.

For the remaining search, I’d use three classical constructions and techniques:

1. **Rectangular cut: a clique blow-up of \(P_4\).** Order the cells by sizes \(s=(k-a,a,b,k+h-b)\). The equitable quotient is tridiagonal, so its characteristic polynomial needs no general determinant routine. Start with \(p_0=1,\ p_1=x-s_1+1\), then use
   \[
   p_i=(x-s_i+1)p_{i-1}-s_{i-1}s_i\,p_{i-2}.
   \]
   At a rational \(q>-1\) avoiding roots of the \(p_i\), the sign changes in \(p_0(q),\ldots,p_4(q)\) count **exactly** the adjacency eigenvalues above \(q\): the quotient is diagonally similar to a symmetric tridiagonal matrix, and every omitted mode has eigenvalue \(-1\). For the fixed-\(ab\) comparison, only three terms contribute to the Randić deficit:
   \[
   n/2-R=\tfrac12\sum_{i=1}^3s_i s_{i+1}(d_i^{-1/2}-d_{i+1}^{-1/2})^2,
   \]
   where \(d_i\) is the degree in cell \(i\). A classical reference for the graph-spectrum methods is Cvetković, Doob and Sachs, *Spectra of Graphs* (1980).

2. **Line graph: eliminate every leaf in one Schur complement.** Let \(H\) be the bare five-cycle with its optional chord, and let \(\ell_i\) count leaves attached at vertex \(i\). For rational \(t=q+2>1\), the number of line-graph eigenvalues above \(q\) is the positive inertia of the rational **five-by-five** matrix
   \[
   D(H)+A(H)-tI+\operatorname{diag}\!\left(\frac{t\ell_i}{t-1}\right).
   \]
   Indeed, the unsigned incidence identity transfers the count to \(BB^\top-tI\). Its leaf block is \((1-t)I\), which contributes no positive eigenvalues; eliminating it gives the displayed matrix. This tests \(\lambda_2\) itself, not just the necessary trace threshold.

3. **Fixed-\(R\) wiring: degree-preserving switches and double covers.** The classical interchange reference is Fulkerson, Hoffman and McAndrew (1965). For a switch \(uv,xy\mapsto uy,xv\), requiring \(d_u=d_x\) preserves the degree-pair counts and hence \(b\). A useful structured seed, when the degrees fit on \(n/2\) vertices, is to take two copies of a connected graph and cross the copies of one nonbridge edge. The resulting graph is connected, and its adjacency spectrum splits into that of the base adjacency \(A_0\) and that of \(A_0\) with the crossed edge given weight \(-1\). **One rational trial vector** with signed Rayleigh quotient above \(R-1\) would certify a hit: taking entrywise absolute values gives an unsigned Rayleigh quotient at least as large in the other block. The triangle and induced claw must still be checked in the resulting graph.
