I do not know an explicit counterexample. Two classical tools narrow the search: the Liu–Xu \(n\)-point recursion rules out the proposed separating-term signal in all three genus-22 tests, and the DVV equation gives a short proof that **\(\nu_{17}(D_{24})=3\)**. That leaves the diagonal tests as the unresolved candidates. The deductions below are mine; I am not attributing these particular computations to the cited authors.

**1. Diagonal tests: use the Liu–Xu \(n\)-point function.** Its all-ones specialization is exactly the recurrence in the question. Two useful normalization checks are \(A(g,1)=1/(24^g g!)\) and \(A(0,n)=n^{n-3}\), the latter including the unstable conventions. The cyclic-orbit argument works even though \(A\) includes exponents \(0\) and \(1\): string and dilaton reduce those terms with integer coefficients, so the same denominator bound applies. I would use exact rationals and reduce only at the end; reducing each recurrence row modulo \(p\) loses information when \(p\mid 2g+n-1\). I do not have a verified residue for any of the three diagonals.

**2. Genus 22: none of the proposed separating sums reaches valuation \(-11\).** A useful shortcut is to apply the *multivariate* Liu–Xu recursion before specializing. Let \(U(g,n)\) bound the maximum exponent of \(5\) in any coefficient denominator. Take \(U(0,n)=0\), \(U(g,1)=\nu_5(g!)\), and, for \(g>0,\ n>1\), take
\[
U(g,n)=\nu_5(2g+n-1)+
\max\!\left(U(g-1,n),\
\max_{\substack{1\le j<n\\0\le h\le g}}
[U(h,j)+U(g-h,n-j)]\right).
\]
This bound works because multiplication or division by \(\sum x_i\) does not change the minimum coefficient valuation (the Gauss valuation), and \(2,12\) are \(5\)-units.

Here is the small integer calculation specifying the bound for all variants. With \(r\) replacements, let one side receive \(a\) sixes, \(b\) sevens and \(c\) twelves. Dimension forces \(a+c=2\), so its genus is \(h=8-2a+2b\); string removes the node insertion and leaves \(b+2\) marks. The other side then has genus \(22-h\) and \(5+r-b\) marks. Maximizing
\[
U(h,b+2)+U(22-h,5+r-b)
\]
over \(0\le a\le r,\ 0\le b\le3+r,\ c=2-a\) gives respectively **\(8,8,9\)** for \(r=0,1,2\). The labelled multiplicities and the DVV factor \(1/2\) cannot worsen these bounds. This rules out the proposed signal, not every possible genus-22 witness.

**3. Genus 24: Dijkgraaf’s two-point formula supplies a seed that DVV propagates.** In genus \(8\), string and the two-point formula give
\[
17\langle\tau_0\tau_{12}^2\rangle_8
=2\cdot17\langle\tau_{11}\tau_{12}\rangle_8
\equiv \frac{2\cdot8!}{2^8\,16!}\binom73
\equiv 8\pmod {17}.
\]
Indeed, only the \(k=8\) summand of the two-point formula has a \(17\) in its denominator; its polynomial factor is \((xy)^8(x+y)^7\).

Now pivot DVV at \(\tau_2\) in \(\langle\tau_2\tau_{12}^4\rangle_{16}\). After scaling by \(17^2\), the nonseparating term vanishes, and the separating term is \(3\cdot8^2\not\equiv0\): the four twelves split into two unordered pairs. Thus either this integral or its join \(\langle\tau_{13}\tau_{12}^3\rangle_{16}\) has a nonzero scaled residue.

To see why this forces the genus-24 result **without assuming that individual splits cannot cancel**, collect the \(\tau_0\)-inserted residues of genera \(8\) and \(16\) into exponential generating series in variables \(t_d\) for the other marks, scaled by \(17\) and \(17^2\), respectively. The genus-8 series is nonzero in mark degree \(2\). The genus-16 series is nonzero in some degree at most \(5\): by string, inserting \(\tau_0\) multiplies the corresponding \(n\)-point polynomial by \(\sum x_i\), which is injective modulo \(17\).

The product of their first nonzero homogeneous components is nonzero over \(\mathbb F_{17}\). Its mark degree is at most \(7\), so all factorials encoding labelled multiplicities are units. If every scaled genus-24 residue vanished, the \(\tau_2\) DVV equations in that degree would instead set this product to zero: the joins and genus-\(0+24\) terms vanish by assumption, genus \(23\) vanishes by the bound, and \(8+16\) is the only surviving positive-genus split. This contradiction proves the lower bound \(3\); Theorem 1.4 gives the matching upper bound.
