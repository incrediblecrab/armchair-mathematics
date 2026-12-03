REPORT:

No counterexample. The ordinary and two-block MacWilliams relaxations are **exactly feasible through seven designated full sites**. They cannot prove that every placement has a 5-sum or a 30-sum. The realized matrices point the other way: all **2,333,760** labeled configurations tested had \(N_5=0\) but \(N_{30}\ge 663{,}459{,}765\). This supports the 17-site hypothesis on that family; it does not settle the hypothesis or the conjecture.

**Exact LP result.** At the critical profile \((4^7,3^{10})\), there are 16,572 scalar orbits of two-block compositions with digit sum divisible by five. Of these, 4,312 are forbidden. The rational certificate has positive weight on every one of the 12,259 allowed nonzero orbits. Writing \(H=\{x\in\mathbb F_5^{17}:\sum x_i=0\}\), its integer weights \(w\), with \(w(0)=0\), satisfy
\[
T=\sum_{x\in H}w(x)=156462174982150587072,\qquad
\min_{y\in H}\left(5\sum_{x\cdot y=0}w(x)-T\right)=-304969437497312.
\]
Set \(f(0)=1\) and \(f(x)=(5^9-1)w(x)/T\) otherwise. Its total is exactly \(5^9\). By scalar invariance, the minimum Fourier coefficient has numerator **30205572286102345600** over denominator \(4T\), so the MacWilliams dual is nonnegative and has total \(5^8\). This is a feasible *formal enumerator*, not a code. The apparent exclusion at two full sites in the stronger ordinary test came from forbidding a composition if it fit **any** placement of the full sites; the actual two-block test was feasible.

**Exact realized-family result.** Take three private sites \(e_5,e_6,e_7\) and any fourteen vertices of \(\{0,1\}^4\) in the first four coordinates. Give any seven of the seventeen sites multiplicity four and the rest three. Private coordinates force all private picks to be zero. A five-sum from the cube would require five identical vertices, so \(N_5=0\) throughout. The search covered all \(\binom{16}{2}\binom{17}{7}\) labeled configurations. The minimum \(N_{30}\) decreased as more full sites were assigned to private axes; with all three private sites full, the minima for omitted-vertex distances \(1,2,3,4\) were respectively \(663{,}459{,}765\), \(1{,}038{,}558{,}320\), \(1{,}655{,}374{,}050\), and \(2{,}507{,}068{,}440\).

To rebuild the minimizer, omit \(0000\) and \(1000\), give each private site multiplicity four, and give the surviving cube vertices, in lexicographic order, multiplicities
\[
(3,3,4,3,4,4,4,3,3,3,3,3,3,3).
\]
Independent enumeration of all \(5^9\) kernel words found exactly **25,109** capacity-fitting words of residue sum 30. Summing \(\prod_i\binom{c_i}{w_i}\) over them gave **\(N_{30}=663{,}459{,}765\)**. Thus even the minimizing placement is not an avoider.
