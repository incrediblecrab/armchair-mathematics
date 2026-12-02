REPORT:

The two-torus hypothesis succeeds. For every prime power \(q\ge2\), the action of \({}^3D_4(q)\) on the cosets of the parabolic with derived Levi \(\mathrm{SL}_2(q^3)\) satisfies
\[
\delta(G/P)\ge \frac14\left(1-\frac1{q^4-q^2+1}+\frac{q^2}{q^2+q+1}\right)
\ge \frac{34}{91}>\frac{89}{325}.
\]
The lower bound increases from \(34/91\) at \(q=2\) to a limit of \(1/2\). This rules out the entire parabolic family as a source of counterexamples, not all finite simple groups.

**Exact certificate at degree 819.** At \(q=2\), the computation found three regular semisimple classes of order \(13\), each of size \(16{,}257{,}024\), and three of order \(21\), each of size \(10{,}063{,}872\). None meets \(P\): its odd-order elements inject on their cyclic subgroups into the Levi \(\mathrm{SL}_2(8)\), where odd element orders divide \(7\) or \(9\). Thus these six classes alone certify \(78{,}962{,}688\) derangements out of \(211{,}341{,}312\) elements, a proportion of \(34/91\), exceeding the target by \(227/2275\). This is a subtotal, not a claim about the full value of \(\delta\).

**Uniform computation.** Number the outer nodes \(1,2,3\), the central node \(4\), and take \(\tau=(123)\). Enumeration of the 192 Weyl elements gave centralizer order \(4\) for each of \(s_4s_1\tau\) and \(-s_1\tau\), hence weight \(1/4\) each. The first torus has order \(N=q^4-q^2+1\), coprime to \(|P|\). The second has order \(M=(q+1)(q^3-1)\) and is cyclic: two \(3\times3\) minors of its simple-coroot presentation \(q(-s_1\tau)-I\) are \(q^3-1\) and \(-q\), which are coprime.

The split Levi torus has exponent dividing \(A=q^3-1\); the other Levi torus has order \(L=(q-1)(q^3+1)\). In the cyclic torus of order \(M\), the exact number of elements whose order divides neither is
\[
M-\gcd(M,A)-\gcd(M,L)+\gcd(M,A,L)
=M-A-(q^2-1)+(q-1)=q^4-q^2.
\]
If an element fixes a coset, its semisimple part must also fix that coset. Torus averaging for the semisimple-order condition therefore gives the stated lower bound from the fractions \((N-1)/N\) and \((q^4-q^2)/M\), without assuming every derangement is semisimple.
