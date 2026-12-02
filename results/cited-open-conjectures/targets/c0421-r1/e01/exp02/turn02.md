REPORT:
No counterexample was found. For **all 609 primes** \(p\equiv1\pmod4\) below \(10{,}000\), the last three rows failed to cover the nonresidues. Even after testing **every** row through \(m=(p-1)/2\), at least one third of the nonresidues survived at each prime. That minimum was attained at \(p=13\), where exactly \(6\) and \(8\) survived.

The class-number prediction \(2d_m=h(-4p)\) held at all 609 primes, counting reduced primitive positive forms independently. The preceding two rows contributed very little: the largest \(d_{m-2}+d_{m-1}\) was **5**, attained at \(p=5237\). For every tested \(p>5000\), at least \(2625/2690\) of the nonresidues survived the last three rows; this minimum occurred at \(p=5381\). The three-row cover therefore looks unpromising, not close to producing a counterexample.

For an exact certificate at the largest tested prime, \(p=9973\), the three gcd degrees were \((d_{4984},d_{4985},d_{4986})=(0,0,23)\), leaving \(4963\) nonresidues; \(2872\) survived all rows. The least witness was \(c=8\):
\[
8^{4986}\equiv-1,\qquad \prod_{r=0}^{4986}Q_r(8)\equiv7408\pmod{9973}.
\]
These results are reproducible by enumerating the nonresidues, starting with \(Q_0(c)=Q_1(c)=1\), and iterating \((r+1)Q_{r+1}(c)=(2r+1)c^{r\bmod2}Q_r(c)-rQ_{r-1}(c)\) modulo \(p\). The evidence favors Conjecture 1.7 in the tested progression; it does not prove it.
