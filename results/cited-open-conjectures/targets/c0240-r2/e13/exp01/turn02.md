REPORT:

**One period-five row sufficed for every seven-set in \(\mathbb Z/35\).** The search covered all 8,109 affine classes, representing all 6,724,520 labeled seven-sets. For each representative, the seven columns gave exactly 128 distinct subset XORs on every one of its 35 translates: 283,815 translate checks in total. No class needed two rows. Thus the maximum density is exactly \(1/128\) throughout this case; there is no counterexample here.

**Reproducible certificate.** For \(B=\{0,1,3,8,13,15,21\}\), take \(a=27521,\ d=55301,\ u=9,\ h=26\). Write \(9i\bmod 35=j+5k\), \(0\le j<5\). The column at \(i\) is
\[
\bigl(a_j\beta^k,\ d_j\beta^{3k},\ \operatorname{bit}_{i\bmod5}(26)\bigr),
\qquad \beta^3=\beta+1,
\]
with field digits and bits read low-bit first as in the log. On shifts \(t=0,\ldots,4\), the unique dependencies of the six-row seed have residue-parity masks \(8,2,12,16,20\), respectively. Each has binary dot product \(1\) with \(26\), so the appended row breaks all five dependencies. The direct XOR check confirmed rank seven on all 35 shifts.

The search needed only the first nine seeds, all with \(a=27521\). In the listed order of \(d\), they first certified \(7368,608,58,53,9,7,1,3,2\) classes. The SHA-256 of the ordered witness records was `58341fd2f20f2283b1c8797d22f078ea29388e5218e3dcedb06b9aa77f0bfab3`.

The rank check gives the sharp bound directly from the definition: two family indicators agree on a translate of \(B\) contained in their intersection, but no nonzero word of the seven-dimensional row space vanishes on any translate. Each of its \(2^{28}\) cosets therefore holds at most one family member. All supersets of \(B\) attain \(2^{28}\). This confirms the certificate hypothesis at \(n=35,\ |B|=7\), not the conjecture in general.
