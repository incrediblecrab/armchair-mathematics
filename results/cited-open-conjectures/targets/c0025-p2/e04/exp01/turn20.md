REPORT:

No counterexample was found. The smallest certified proportion was **\(89/325\)**, attained by the Tits group \(G={}^2F_4(2)'\) on the 2,925 lines of the Ree–Tits octagon. This is equality, not a strict hit.

**Exact certificate.** Let \(H\) be a line stabilizer, of order \(6{,}144\). In the \(G/H\) row, the only cyclic-subgroup columns with zero mark have orders \(5,10,13\), one class each. Their normalizers have orders \(200,40,78\), respectively. A column represented by \(K\) accounts for \([G:N_G(K)]\varphi(|K|)\) elements, so the omitted counts give
\[
D=359{,}424+1{,}797{,}120+2{,}764{,}800=4{,}921{,}344,
\qquad \frac{D}{17{,}971{,}200}=\frac{89}{325}.
\]
Thus \(89|G|-325D=0\). The orientation check independently gave \(48\) derangements out of \(168\) for \(\mathrm{PSL}_3(2)\) on seven points, exactly its elements of order seven.

**Scope.** The reconstructed search covered all maximal-stabilizer actions of the 73 nonabelian simple groups of order at most \(3{,}000{,}000\). Their minimum was \(2/7\), attained at index \(7\) in \(\mathrm{PSL}_3(2)\) and index \(21\) in \(\mathrm{PSL}_3(4)\). The full simple \(\mathrm{PSL}_2(q)\) family also has minimum \(2/7\): exact counts covered 602 prime-power parameters through \(q=4096\), and uniform bounds on Dickson’s subgroup types excluded the tail. Additional checks included \(A_{11},A_{12},A_{13},M_{23},M_{24}\) and the Tits group.

GAP and TomLib were unavailable offline, so this was **not an exhaustive TomLib catalogue scan**. The tested actions support the proposed sharp bound; they do not settle Question 2.24.
