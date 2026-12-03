REPORT:
No counterexample. All **823,289** eligible triples \((\mu,\lambda,d)\) passed across all **273** requested three-column shapes of sizes \(12\) through \(22\), with \(1\le d\le 2|\mu|\), \(|\mu|-\ell(\lambda)\ge5\), and \(\ell(\lambda)\ge m^*\).

Of these triples, 665,674 had \(\lambda_1>3\) and were zero by triangularity. Among the remaining **157,615**, exact computation gave **25,749 zeros** and **131,866 nonzero Laurent polynomials**, none with a negative coefficient. This included 3,410 triples with rectangular \(\mu\) and 106,824 with all three row lengths present, counting only \(\lambda_1\le3\).

I used (5.1) for the two-column inputs and solved vertical Pieri in increasing third-column height **before** substituting \(t=q^{-d}\), so no case was dropped for a singular specialized pivot. At \(n=12\), the resulting 19 width-at-most-three Macdonald polynomials also passed all 171 pairwise orthogonality checks using (2.1) at \((q,t)=(2,3)\).

Two exact benchmarks, with \(C_d(\mu,\lambda)=[s_\lambda]J_\mu(x;q,q^{-d})/(q-1)^{|\mu|}\) and \([j]=1+\cdots+q^{j-1}\), are
\[
C_1((3^4),(3^2,2^2,1^2))=q^{-22}[4][3]^3[2]^5
\]
and
\[
C_2((3^2,2^2,1^2),(3,2^3,1^3))
=q^{-62}[10][7]^2[6][5][4]^3[3][2]^3
(1+q+2q^2+3q^4+2q^6+q^7+q^8).
\]

The proposed search range is exhausted. Its evidence favors Wilson’s conjecture but does not establish positivity beyond the tested range.
