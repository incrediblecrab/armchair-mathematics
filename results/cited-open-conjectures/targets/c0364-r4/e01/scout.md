I don’t know an explicit counterexample. The proposed ribbon seed satisfies the quadratic law at **every** scale, and a dominance argument rules out one nonrectangular Kostka subfamily throughout the proposed degree range. Both support the conjecture, but neither settles it.

**1. Ribbons: an exact certificate for the seed.** The classical tools are skew Jacobi–Trudi and Pieri, as in Stanley’s *Enumerative Combinatorics*, vol. 2. For the seed, the LR rule also gives a short all-scale check. In a tableau of shape \(M(5,4,3,2)/M(3,2,1)\) and content \(M(4,2,2)\), let \(a,b\) count the ones in rows two and four. Row four has no twos: when its threes have been read, the ballot condition already requires all \(2M\) twos to have been read. The row-by-letter counts are therefore
\[
\begin{pmatrix}
2M&0&0\\
a&2M-a&0\\
2M-a-b&a&b\\
b&0&2M-b
\end{pmatrix}.
\]
The rightmost \(M\) cells of each lower row lie under the preceding row and cannot contain ones. This gives \(0\le a,b\le M\) and \(a+b\ge M\). Conversely, these bounds suffice: the \(M-a\) overlapping twos in row two lie above threes in row three because \(b\ge M-a\), and reading each row right to left satisfies the ballot inequalities. Each pair determines one tableau. Thus the count is \(\binom{M+2}{2}\), giving **\(3,6,10,15\)** at \(M=1,2,3,4\).

**2. Fractional vertices: use a known construction, not saturation alone.** De Loera and McAllister’s *Vertices of Gelfand–Tsetlin Polytopes* is a direct lead connecting the second and third searches. Their tiling method groups entries joined by tight interlacing inequalities. After boundary values are fixed, full column rank of the row-sum equations on the free tile values certifies a vertex. They construct nonintegral vertices of fixed-weight GT polytopes; the disjoint-row Pieri construction in the question transports the corresponding Kostka counts to LR counts at every scale. **I don’t know an example of theirs with base count three.** That is the filter to apply first. If the three base arrays are noncollinear, any feasible rational point outside their triangle suffices: at its denominator \(q\), it gives a tableau distinct from all \(\binom{q+2}{2}\) sums of base arrays. No vertex proof is then needed.

**3. Kostka fibers: prune the whole \(p=s=1\) subfamily.** Write \(\rho=(u,v^{n-2},0)\). Among sorted integral contents strictly dominated at every proper prefix, the greatest in dominance order is
\[
a^\star=(u-1,v^{n-2},1):
\]
each proper prefix sum is exactly one below that of \(\rho\). Classical type-A weight-string monotonicity gives \(K_{\rho,a}\ge K_{\rho,a^\star}\): transferring a unit from a larger coordinate toward a smaller one cannot decrease multiplicity.

In fact \(K_{\rho,a^\star}=n-1\). The \(u-1\) ones fill all but the last cell of the top row. Its last letter can be any \(\ell\in\{2,\ldots,n\}\). Each of the \(v\) columns of height \(n-1\) omits one letter; content forces the multiset of omissions to be \(v-1\) copies of \(n\) and one copy of \(\ell\). Weak row increase orders those columns uniquely. Thus the exact minima **within this subfamily** are **\(4,5,6\)** for \(D=n-2=3,4,5\), respectively. The other block multiplicities and the broader ribbon and hive searches remain open here.
