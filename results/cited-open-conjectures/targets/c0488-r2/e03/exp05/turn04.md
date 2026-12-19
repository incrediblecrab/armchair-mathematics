REPORT:

**The 22-point residual hypothesis is ruled out.** On any reduced \((3,4,4)\) host with irreducible cubic surface \(S\), every 22-point subset \(Y\) has cubic evaluation rank at least **15**, one above the required cap. The paper’s 12th allowed tuple is \((1,2,1,0)\), giving \(H'_{12}(4,3)=16+8+1=25\). No counterexample was found.

**Exact searches.** All 16 proposed characteristic-zero hosts are reduced of degree 48. For each choice of \(D\), the curve \(V(S,D)\) consists of 12 distinct lines. Arithmetic in \(\mathbb Z[\omega]\) verified that for every \(k=8,\ldots,15\), \(G\) misses all 30 intersecting line pairs’ intersection points and restricts on each line to \(As^4+Bt^4\) with \(AB\ne0\). Starting from all \(\binom{12}{4}=495\) four-packet seeds per host, exact span closure over \(\mathbb F_{499^2}\) gave a maximum of **20 points at rank at most 14** in every case. The 48 points remain distinct under specialization, so this is also an upper bound in characteristic zero. It is attained: for the plane-product \(D\) and \(k=8\), take the cuts by \(G\) on the five lines \(x_0=-u x_1,\ x_2=-v x_3\) with \((u,v)=(1,1),(1,\omega),(1,\omega^2),(\omega,1),(\omega,\omega)\). Their exact cubic rank over \(\mathbb Q(\omega)\) is 14.

On the 45 Hermitian \(\mathbb F_4\)-points, rejecting five collinear points left **no** eligible 22-point set. By symmetry one can fix a tangent plane of maximum occupancy \(c\), where \(7\le c\le12\). For these six occupancies, the necessary quadratic rank caps on the \(22-c\) outside points were respectively \(7,7,6,5,5,5\): multiplying quadrics by the plane equation adds their outside rank to the cubic rank already imposed inside. Exact enumeration found zero outside subsets meeting the cap and occupancy bound in every case, before any quartic certificate was needed.

**Why even unseeded subsets fail.** Suppose \(H_Y(3)\le14\). At least six independent cubics vanish on \(Y\), so choose one, \(C\), independent of the irreducible \(S\). A general quartic in the host pencil completes \(S,C\) to a \((3,3,4)\) complete intersection \(X'\): no curve component of \(V(S,C)\) lies in both host quartics. The residual \(T\) to \(Y\) has length \(36-22=14\). The complete-intersection pairing, with socle degree 7, gives
\[
H_T(3)=H_{X'}(3)-22+H_Y(3)\le18-22+14=10.
\]

If \(T\) is nonplanar, its Artinian reduction starts \((1,3,h_2,h_3)\), so \(h_2+h_3\le6\). Macaulay growth forces \(h_3\le3\): if \(h_2\le2\), then \(h_3\le2\), and otherwise the sum bound suffices. Since \(T\) lies in a finite quartic base locus, Corollary 2.12 bounds the tail after degree three by \(2,1,0\). Thus its length is at most \(10+2+1=13\). If \(T\) is planar, \(S\) restricts to a nonzero plane cubic, and a quartic through \(X'\) can avoid each of that cubic’s components because the degree-four equations of \(X'\) have finite base. Bézout then bounds the length by 12. Both contradict 14, even for nonreduced \(T\).

This excludes the proposed route to a 26-point complement; it does not establish the conjecture for arbitrary quartic base loci.
