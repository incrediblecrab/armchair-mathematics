REPORT:

**No counterexample was found.** For all 161 primes \(7\le q\le971\) and every \(L=3^a5^b\) with \(a,b\ge0\), the non-cyclotomic part is exactly \(2E_q(x^{2L})\), with \(E_q(x^{2L})\) irreducible over \(\mathbb Q\). More strongly, for **every** prime \(q>5\), a mixed lift cannot create a split absent from \(E_q\). The lift mechanism is ruled out; reducibility of a larger base remains open.

**Starting pair \((315,630)\).** The exact sum is \(2E_7(x^6)\). There are no cyclotomic factors to remove, and \(E_7(x^6)\) is irreducible of degree \(144\). A reproducible certificate starts with \(E_7(Y)=Y^{12}T(Y+Y^{-1})\), where
\[
T(z)=1+z(z+1)(z^{10}-12z^8+53z^6-103z^4+80z^2-16).
\]
The squarefree factor degrees of \(T\) are \((2,10)\) modulo \(2\) and \((6,6)\) modulo \(3\), leaving no possible proper rational factor degree. Exactly six of its twelve roots lie in \((-2,2)\): one such root \(t\) makes \(t^2-4\) negative at a real embedding, proving \(E_7\) irreducible, while the other six rule out cyclotomicity. Exact rational factorization of \(E_7(Y^r)\) gave one factor each, of degrees \(48,72,120\) for \(r=2,3,5\), respectively.

**Why larger lifts cannot help.** For every prime \(q\ge11\), the root power sums of \(E_q\) satisfy \((S_1,S_2,S_3,S_5)=(-1,1,2,4)\). If \(E_q\) is irreducible and a root is an \(r\)-th power in its own number field, the necessary Newton-sum congruence is \(S_r\equiv S_1\pmod{r^2}\). The computed residues of \(S_r-S_1\) are instead \(2,3,5\) modulo \(4,9,25\). Since \(4\nmid 2L\), Capelli’s criterion makes these three obstructions exhaustive.

**What remains.** Exact factorization through \(q=109\) and modular trace-polynomial certificates through \(q=971\) proved base irreducibility. Independently, the cyclotomic-order sieve for \(\Phi_{15}E_q\) left only orders \(1,12,15\); exact residue and multiplicity checks showed that only the prefactor \(\Phi_{15}\) survives, for every prime \(q>5\). For \(977\le q<1601\), a modular sieve excluded base factors of degrees \(1\)–\(23\); for \(q\ge1601\), the exact root-radius bound \(134/133<2^{1/92}\) excludes them by Dimitrov’s house bound. Thus a counterexample in this family would already occur at \(L=1\), with \(q\ge977\) and at least two base factors, each of degree at least \(24\).
