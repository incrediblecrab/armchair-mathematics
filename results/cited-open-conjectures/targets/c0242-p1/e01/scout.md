**No counterexample. The square-row construction can be ruled out for every \(t\ge 46\)** under the two proposed reflection restrictions. It does produce three exact zero window sums at \(n=8464\); the fourth is nonzero and cannot be repaired by either free endpoint. This is negative evidence for that construction, not a proof of the conjecture.

**1. Square rows: binary Krawtchouk polynomials.** A classical source is MacWilliams and Sloane, *The Theory of Error-Correcting Codes*. The useful identity is
\[
[z^r](1-z)^2(1+z)^{n-2}
=\binom nr\frac{(n-2r)^2-n}{n(n-1)}.
\]
The following exclusion is a deduction from the identity. Put \(n=4t^2\), \(N=n-3\), \(k=2t^2-t\), \(\ell=n-k\), and \(c_j=\binom Nj\). At \(r=k\) the identity gives \(c_{k-3}+c_k=c_{k-2}+c_{k-1}\).

Take \(G\) to select exactly \(\{k-1,k,\ell-1,\ell\}\). Its exact window sums are
\[
(S_0,S_1,S_2,S_3)=(0,0,0,R_t),\qquad
R_t=(-1)^{k-3}\frac{2\binom nk}{(k+1)(\ell+1)}.
\]
Indeed, writing \(D_j=c_j-c_{j-1}\), direct substitution gives \(S_h=(-1)^{k-h}(D_{k-h}-D_{k+h-2})\); the adjacent-binomial recurrence gives the displayed \(R_t\). Thus at \(t=46\) the selected weights are **4185, 4186, 4277, 4278**, and the obstruction is exactly \(-2\binom{8464}{4186}/(4187\cdot4279)\).

To see why this exhausts the search, set \(x=k-3\). In either restricted window, the four coefficients \(c_x,\ldots,c_{x+3}\) are strictly increasing, with largest-to-smallest ratio at most \((\ell/(k-2))^3<2\). Hence a nonzero signed relation with coefficients in \(\{-1,0,1\}\) must equate two terms to two terms. By strict ordering, only **outer pair equals inner pair** is possible. Restoring the alternating signs, the four exceptional reflection differences must therefore be zero throughout or have pattern \(\pm(1,1,-1,-1)\).

Both windows cannot have the nonzero pattern: that pattern in window 0 forces \(F(x+2)=F(N-x)\), making the second exceptional difference in window 1 zero. Since the full reflection edges form a connected path, their differences determine a nonconstant binary assignment uniquely once the sign is fixed. Up to complementation, the possibilities on \(0,\ldots,n-2\) are consequently a constant, \(G\), or \(G\) shifted one weight left; these realize, respectively, neither exception, only window 0’s, or only window 1’s. For \(G\), keeping \(S_2=0\) fixes \(F(n-1)\), and \(F(n)\) can change \(S_3\) by at most one. For the left shift, \(S_2\) already equals \(R_t\) before the endpoint change. Since \(|R_t|>1\), neither works. A constant prefix forces both endpoints to continue the constant.

**2. Five weights: Kummer’s carry theorem gives a sieve before computing \(C_b\).** The two required equations imply
\[
\frac{C_a}{C_0}=\frac{b^2}{2(b^2-a^2)},\qquad
v_2(C_a)-v_2(C_0)=2v_2(b)-1.
\]
Thus the valuation difference must be **positive and odd**, testable by binary carry counts alone. For survivors, write \(C_a/C_0=u/v\) in lowest terms using the adjacent-binomial product. Then \(2u/(2u-v)=(b/a)^2\): its reduced numerator and denominator must both be squares, and the denominator of its square root must divide \(a\). These are rejection tests, not certificates; I have no verified hit or range exclusion for this family.

**3. Periodic profiles: Gaussian periods, Fleck’s congruence, and Horowitz–Sahni subset sums.** Gaussian periods are the classical Fourier grouping for multiplicative cosets; quadratic and quartic residues give explicit unions of 16 and 8 of the proposed cosets. Fleck’s congruence gives the stronger common divisor \(p^{\lfloor(N-1)/(p-1)\rfloor}\) for each signed residue-class sum, but still does not imply a single integer zero. For exclusion, the proposed Horowitz–Sahni split is more decisive: no nonempty opposite-sum match modulo one prime rules out the entire coset family at that \((n,p)\). I have no verified modular exclusion or integer certificate for those parameters.
