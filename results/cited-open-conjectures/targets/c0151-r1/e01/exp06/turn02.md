REPORT:

**No counterexample can first arise by tensoring with \(K_q\).** The proposed reduction is valid, and the entire three-parameter Mycielski \(C_7\) base family satisfies (3) strictly. This rules out that search route, not a counterexample among other bases.

For a base \(H\) of order \(N\) and clique number \(\omega\ge2\), put \(P=s^+(H)\), \(M=s^-(H)\), \(T=2|E(H)|\), and \(B=N^2(1-1/\omega)^2\). The all-ones Rayleigh quotient gives
\[
M=T-P\le T-(T/N)^2
=\frac{N^2}{4}-\frac{(N^2-2T)^2}{4N^2}\le B.
\]
The eigenvalues of \(K_q\) give \(s^+(H\times K_q)=(q-1)^2P+(q-1)M\). For \(q\ge\omega\), the product retains clique number \(\omega\), and its exact squared slack is
\[
q^2B-s^+(H\times K_q)
=(q-1)^2(B-P)+(q-1)(B-M)+qB.
\]
Thus if \(P\le B\), the product has slack at least \(qB>0\); if \(P>B\), the base itself is the simpler witness. For \(2\le q<\omega\), the product has clique number \(q\) and \(s^+(H\times K_q)\le(q-1)^2T<(q-1)^2N^2\), so those orders cannot give a violation either.

For the Mycielski base, replace each original \(C_7\) vertex, each shadow, and the apex by independent sets of sizes \(a,b,c\), respectively, retaining all edges between adjacent cells. Then \(\omega=2\), \(N=7a+7b+c\), and \(T=14a^2+28ab+14bc\). Three consecutive original cells have negative eigenvalue \(-\sqrt{2}\,a\); the shadows and apex induce \(K_{7b,c}\), with negative eigenvalue \(-\sqrt{7bc}\). Their unit eigenvectors extend by zero to orthogonal vectors. For each such vector \(u\), its squared negative Rayleigh quotient is at most \(u^\top A_-^2u\), where \(A_-\) is the negative spectral part. Hence the two contributions add to give \(M\ge2a^2+7bc\). Subtracting from \(T\) yields the exact certificate
\[
\boxed{N^2-4s^+(H)\ \ge\ (7b-a-c)^2+12ac\ >0.}
\]
It covers every positive integer triple \(a,b,c\), without a parameter cutoff.
