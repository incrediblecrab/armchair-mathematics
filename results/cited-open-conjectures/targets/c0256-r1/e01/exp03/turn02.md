REPORT:
Both modulus-128 SAT instances were **UNSAT**: with every antipodal pair nonempty and exactly 17 pairs doubled, neither 9 nor 10 odd doubled pairs is possible.

The exact certificate is stronger. Since \(B_3(0,0,0)=\{0\}\), fiber coverage forces \(64\in A\). It also forces some \(x\in\{32,96\}\) into \(A\), so \(2x=64\in A\). In any coset \(Q\) of \(\langle x\rangle\), for each omitted point \(t\in Q\), the subset sums give
\[
B_3(x,x,t+x)=\{x,64\}\cup(Q\setminus\{t\}).
\]
The computation verified this identity for all \(32\cdot4=128\) choices of \((Q,t)\) for each \(x\). Thus selecting any three points of a coset completes a cube, and \(|A|\le 32\cdot2=64\).

The proposed 81-residue lift is therefore impossible regardless of the odd count. It gives no counterexample and does not settle the unrestricted conjecture.
