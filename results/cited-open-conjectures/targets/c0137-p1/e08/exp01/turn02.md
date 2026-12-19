REPORT:

**No equal-totient sum \(\Phi_n+\Phi_m\) has a monic quartic divisor with constant term \(2\).** The exact search found no candidate counterexample. Together with the resultant cutoff, this rules out the proposed mechanism for all indices, but does not prove Nicol’s conjecture.

| Exact search count, \(D=\varphi(n)=\varphi(m)<3000\) | Result |
|---|---:|
| Indices \(n>1\) / largest index | 5,806 / 13,860 |
| Distinct totients / groups with at least two indices | 790 / 789 |
| Unordered distinct pairs, including 1,935 odd doublings | 62,663 |
| Quartics in the coefficient box / without real roots / also irreducible | 5,819 / 1,498 / 1,483 |
| Quartic–pair combinations covered | 92,929,229 |
| Residue evaluations / opposite-residue matches | 8,608,815 / **0** |

The index enumeration adjoined prime powers in increasing prime order, stopping when the totient reached 3,000. For each index, I computed the integer \(V_n=\Phi_n(257)\) by exact division of \(257^n-1\) by \(\prod_{d\mid n,\ d<n}V_d\). If \(F\mid\Phi_n+\Phi_m\), then \(V_n\equiv -V_m\pmod{|F(257)|}\). No pair passed this necessary test, so none required polynomial division.

For **\(D\ge3000\)**, the supplied radius bound \(R=100/71<\sqrt2\) puts both conjugate-pair moduli of a putative quartic in \([\sqrt2/R,R]\): their product is \(\sqrt2\). Thus every inverse root modulus is below \(249/250\), and the Möbius product bound gives
\[
\log|\operatorname{Res}(F,\Phi_n)|\ \ge\ D\log 2-2000\ >0.
\]
But outside odd doublings, distinct equal-totient cyclotomics generate the unit ideal. At a root of \(F\) their values are negatives, hence units, forcing the resultant to have absolute value **1**. For odd doublings the sum divided by \(2\) is monic with constant \(1\), excluding \(F\); identical indices leave non-cyclotomic part \(2\).

The irreducibility filter loses no quartic divisor: a reducible monic quartic without real roots and with constant \(2\) would contain a monic quadratic with constant \(2\), whose conjugate roots have modulus \(\sqrt2>R\).
