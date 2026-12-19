REPORT:

No counterexample exists in the tested class. For every \(11\le n\le25\), every tree \(T\) of maximum degree 3 with exactly one fewer leaf than the complete tree \(C_n\) satisfies \(\rho(T)>\rho(C_n)\).

The smallest gap occurred at \(n=24\). A near-minimizer is easy to rebuild: start with the perfect 22-vertex tree (level sizes \(1,3,6,12\)), choose two leaves with the same parent, and subdivide each of their pendant edges once. The exact bounds are
\[
98.379317\le\rho(C_{24})\le98.379319,\qquad
98.621304\le\rho(T)\le98.621305.
\]
Every candidate at \(n=24\) had radius at least \(98.621304\), so the class-minimum gap lies in \([0.241985,0.241988]\). At every other tested order the gap was at least \(0.274097\).

The search covered **121,968 subdivision placements**, counting symmetric placements separately. Suppressing all degree-two vertices recovers a trivalent core, so allowing repeated edges exhausts the class. The exact all-ones Rayleigh bound \(2\sum_e s_e(n-s_e)/n\) excluded all but 2,558 placements. The rest were separated by integer Rayleigh bounds or by bounding \(\rho(D)\) between the minimum and maximum component ratios \((Dx)_i/x_i\), with \(x=D^k\mathbf1\).

The gap narrowed at orders \(12,16,20,24\), but never reversed. This rules out the one-leaf-deficit hypothesis throughout the tested range; it does not settle the conjecture at larger orders or for other degree sequences.
