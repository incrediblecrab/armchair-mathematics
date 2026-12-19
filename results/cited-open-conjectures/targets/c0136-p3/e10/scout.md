**No counterexample from these tests, and the proposed deficit at \((24,13)\) can be ruled out.** The classical two-point formula and the DVV recursion give the exact congruence
\[
13^4\left(
\langle\tau_2\tau_6^4\tau_{25}^2\rangle_{24}
+\langle\tau_6^4\tau_{25}\tau_{26}\rangle_{24}
\right)\equiv 3\pmod{13}.
\]
Both summands qualify for \(D_{24}\). Thus at least one has valuation \(-4\), proving \(\nu_{13}(D_{24})=4\) using the supplied ceiling. The congruence does not identify which summand is a unit after scaling.

**\((24,13)\): the calculation.** The lower-genus input is \(T=\langle\tau_0\tau_{25}\tau_6^2\rangle_{12}\). Here is a reproducible coefficient calculation for it. By string, \(T=[x^{25}y^6z^6](x+y+z)F_{12,3}\). Normalize the point functions by multiplying by \(\exp(-\sum x_i^3/24)\). Dijkgraaf’s normalized two-point term is \((xy)^r(x+y)^{r-1}r!/[2^r(2r+1)!]\). Iterating first KdV at three points therefore gives \(13^2T\) modulo 13 as the same coefficient in
\[
\sum_{r=6}^{12}
\frac{13^2(2r)!!\,r!}{26!!\,4^{12-r}2^r(2r+1)!}
\sum_{\rm cyc}(x+y)^{13}(xy)^r\big((x+z)(y+z)\big)^{12-r}.
\]
The terms \(r<6\) vanish after scaling; undoing the exponential normalization contributes nothing because the lower genera have at most one factor of 13 in the denominator and \(12!\) is a unit. Now \((x+y)^{13}=x^{13}+y^{13}\) modulo 13. Only the two pairs containing \(x\) can contribute, and the exponent 6 on the other member forces \(r=6\). Each contributes with monomial coefficient one. This gives
\[
13^2T\equiv \frac{2(6!)^2}{2^{25}(12!)^2}\equiv-1\pmod{13}.
\]

Apply DVV at the \(\tau_2\) in the first genus-24 summand, denoting that summand by \(A\) and the second by \(C\). Merging with a \(\tau_6\) has multiplier \(13\cdot15\), so disappears after scaling. A separating component of genus \(h\) with \(i\) of the sixes and \(j\) of the twenty-fives must satisfy \(5i+24j=3h-2\). This excludes \(h=6\); for \(h=12\) it forces \((i,j)=(2,1)\). Using the supplied ceilings, only this equal-genus split survives, with labelled multiplicity \(\binom42\binom21/2=6\). Hence
\[
13^4(15A-2\cdot51\cdot53\,C)\equiv6(13^2T)^2,
\]
which gives the claimed residue.

**\((23,5)\): use polynomial first KdV for the block test.** For a label set \(B\), put \(s_B=\sum_{i\in B}x_i\) and \(H_{g,B}=s_B^2F_{g,B}\), with the ordinary, unnormalized labelled point function. Then first KdV reads
\[
(2g+|B|-1)H_{g,B}
=\frac{s_B^3}{12}H_{g-1,B}
+\frac{s_B}{2}\sum_{\varnothing\ne A\subsetneq B}\sum_{h=0}^g H_{h,A}H_{g-h,B\setminus A}.
\]
The singleton seed is \(x_i^{3g}/(24^g g!)\). This version needs no subset-sum inversions. At the final state, if \(R\) is the right side, the desired residue is exactly \(5^{11}R/(11s_B^2)\bmod5\). Block splits must retain their binomial multiplicities. I have no nonzero specialization or individual tuple for this case.

**\((50,5)\): use the Itzykson–Zuber pure-\(t_2\) background with the Gel'fand–Dikii flows.** A useful exact truncation follows from the stated string equation. Writing \(u=\sum_h\hbar^{2h}u_h\), one has \(u_0=(1-\sqrt{1-2tx})/t\) and, for \(h\ge1\),
\[
u_h=c_h\,t^{3h-1}(1-2tx)^{(1-5h)/2},\qquad c_1=1/12.
\]
Thus only background genera through **8** can enter modulo \(t^{25}\): \(x\)-differentiation cannot lower the \(t\)-order. This truncates the background, **not** the descendant flows, whose explicit powers of \(\hbar\) must still be retained through genus 50. Extract the mixed two-point coefficient before multiplying by \(24!\); that labelling factor is not a 5-adic unit. I do not have a certified residue for this family.
