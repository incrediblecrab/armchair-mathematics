REPORT:

**Consecutive pruning minimizes the distance spectral radius for every height, degree, and number of deleted last-level leaves.** Here “consecutive” means deleting a prefix or suffix in the full tree’s leaf order, so the remaining tree is complete. The comparison does not require the deleted leaves to be interchangeable. It rules out this entire family as a source of counterexamples, but does not settle the conjecture for arbitrary trees.

**Exact example.** Take the full height-3 tree with \(\Delta=3\), numbering its 12 leaves \(0,\ldots,11\) from left to right. Delete \(\{0,1,2\}\) to obtain the complete tree \(C\), or \(\{0,1,4\}\) to obtain \(T\). Both have 19 vertices. Writing \(f_X=D_X\mathbf1\), the exact distance-matrix certificate is
\[
\rho(C)\ \le\ \frac{f_C^\top f_C}{\mathbf1^\top f_C}
=\frac{87572}{1268}
<\frac{277}{4}<
\frac{6155272}{88716}
=\frac{f_T^\top D_T f_T}{f_T^\top f_T}
\ \le\ \rho(T).
\]
The right bound is Rayleigh’s inequality. The left follows because a tree distance matrix has only one positive eigenvalue, so \(D_C^2-\rho(C)D_C\succeq0\).

**General comparison.** Let \(P\) be the packed set of \(k\) holes, \(H\) any other set of \(k\) last-level holes, and \(z=\rho(F-P)\). Omit the trivial cases where there is only one possible set. Write \(K_{ij}\) for the depth of the lowest common ancestor, \(A=zI+2K\), and \(B_H=(A^{-1})_{HH}\).

For each nonroot vertex \(v\), let \(e_v\) indicate its entire descendant subtree, including \(v\). Then \(K=\sum_{v\ne r}e_ve_v^\top\). Compute \(A^{-1}\) by adding these terms from the leaves upward. Within the subtree at \(v\), if \(Q\) is the inverse just before its update and \(u=Q\mathbf1\), the updated inverse is
\[
Q-\frac{2uu^\top}{1+2\mathbf1^\top u}.
\]
Its row-sum vector is \(u/(1+2\mathbf1^\top u)\), so row sums stay positive, starting from \(1/z\). By symmetry, \(u\) is constant on the last-level leaves below \(v\). Thus the update subtracts a positive constant \(a_d\) from every pair of those leaf entries, depending only on the depth \(d\) of \(v\). In particular, for distinct leaves with common ancestor at depth \(\ell\), the inverse entry is exactly \(-\sum_{d=1}^{\ell}a_d\): it strictly decreases with common-ancestor depth.

Now set
\[
q_H=\mathbf1^\top B_H^{-1}\mathbf1
=\max_y\bigl(2\mathbf1^\top y-y^\top B_Hy\bigr).
\]
The optimizer is nonnegative: replacing \(y\) by \(|y|\) cannot decrease the objective because all off-diagonal entries of \(B_H\) are nonpositive. Extend \(y\) by zeros to all leaves. By the inverse calculation, its quadratic penalty is
\[
z^{-1}\|y\|^2-\sum_{d=1}^{h}a_d
\sum_{\operatorname{depth}(v)=d}
\left(\sum_{i\text{ below }v} y_i\right)^2.
\]
Sort the weights in decreasing leaf order onto \(P\), largest first. At any fixed depth, each subtree contains the same number \(m\) of leaves. The \(j\) largest subtree sums in any arrangement total at most the sum of the \(jm\) largest weights; the packed arrangement attains that bound for every \(j\). Hence its subtree sums majorize the originals, increasing their sum of squares at **every depth simultaneously**. The linear term and norm are unchanged. Therefore \(q_P\ge q_H\).

Finally, let \(M=zI-D_F\). For the depth vector \(b\),
\[
D_F=b\mathbf1^\top+\mathbf1b^\top-2K.
\]
This is nonpositive on \(\mathbf1^\perp\), so only the Perron eigenvalue is positive. Since \(0<z<\rho(F)\) by strict Perron monotonicity, \(M\) is invertible and \(\det M<0\). The identity \(M^{-1}-A^{-1}=A^{-1}(A-M)M^{-1}\), together with leaf symmetry of the vectors obtained from \(b,\mathbf1\), gives
\((M^{-1})_{HH}=B_H+c\mathbf1\mathbf1^\top\) with the **same** \(c\) for all \(H\).

Deleting leaves preserves all surviving distances. Jacobi’s complementary-minor identity and the rank-one determinant formula therefore give
\[
\det(zI-D_{F-H})=\det M\,\det B_H\,(1+cq_H).
\]
For \(H=P\) the left side vanishes, so \(c=-1/q_P\). For every \(H\), the last factor is \(1-q_H/q_P\ge0\), while \(\det B_H>0\). Thus \(\det(zI-D_{F-H})\le0\). All non-Perron eigenvalues are nonpositive, so this determinant has the sign of \(z-\rho(F-H)\). Consequently **\(\rho(F-H)\ge\rho(F-P)\)**, as hypothesized.
