**I have no counterexample.** Two of the proposed searches admit a useful restriction: for fixed \(k\ge2\) and gap \(h=n-m\), the degree-\(2k\) coefficient is eventually **strictly positive** as \(m\) grows; for fixed short size \(m\) and deficit \(r\ge1\), the upper-tail coefficient is also eventually strictly positive. Neither result rules out a finite witness. These are deductions from classical identities, not claims that the cited authors proved the conjecture.

**1. Unequal sizes, intermediate degrees — use the Young lattice.** Robinson–Schensted gives \(P_{s,i}=\sum_{\lambda\vdash s,\,\lambda_1=i}(f^\lambda)^2\). Young’s branching rule computes \(f^\lambda\) by summing over removable corners, starting with \(f^\varnothing=1\). This gives an all-integer search. For any candidate, the Frame–Robinson–Thrall hook-length formula gives an independent way to recompute just the four rows in its certificate. The supplied \((3,4,4)\) is a useful check: the full difference must be \(40\), despite the \(-11\) summand.

**2. Low even degrees — use Rains’s unitary moment identity.** Write \(u_k(s)=\sum_{i\le k}P_{s,i}\). Rains identifies \(u_k(s)\) with the \(s\)-th moment of \(X=|\operatorname{tr}U|^2\) for Haar \(U\in U(k)\). For \(n=m+h\) and independent copies \(X,Y\), symmetrization gives
\[
u_k(m-1)u_k(n+1)-u_k(m)u_k(n)
=\tfrac12\mathbb E\!\left[(XY)^{m-1}(X-Y)(X^{h+1}-Y^{h+1})\right].
\]
The integrand is nonnegative. For \(k\ge2\), the support contains an interval immediately below \(k^2\) (vary one eigenvalue near the identity). Restrict \(X,Y\) to two separated positive-mass intervals there, both above some \(c>k^2-1\). The displayed minor is then at least \(C c^{2(m-1)}\) for fixed \(k,h\).

This bound survives the passage from *cumulative* counts to *exact* LIS lengths. Expand \(P_{s,i}=u_i(s)-u_{i-1}(s)\) in the degree-\(2k\) convolution. After removing the displayed minor, every remaining product has indices \(a,b\) with \(ab\le k^2-1\): only the split \(k+k\) attains \(k^2\). Since \(u_a(s)\le a^{2s}\), the total remainder is \(O_{k,h}((k^2-1)^{2m})\). This proves eventual positivity without subtracting nearly equal Regev asymptotics. It gives no numerical cutoff; for the finite search, Gessel’s exact determinant provides a table-independent source:
\[
u_k(s)=(s!)^2[z^{2s}]\det\!\bigl(I_{a-b}(2z)\bigr)_{a,b=1}^{k}.
\]

**3. Fixed upper deficit — use the hook formula directly.** For \(\mu\vdash j\) of length \(\ell\), its factorial form gives
\[
f^{(s-j,\mu)}
=\frac{f^\mu}{j!}\,s^{\underline{j-\ell}}
  \prod_{i=1}^{\ell}(s-j-\mu_i+i).
\]
Thus \(A_j(s)\) is the sum of squares of these polynomials for \(s\ge2j-1\). At the endpoint the only non-fitting tail is \((j)\), and its product vanishes. Since \(\sum_{\mu\vdash j}(f^\mu)^2=j!\), the leading term of \(A_j(s)\) is \(s^{2j}/j!\).

Consequently the proposed \(F(n)\) has **exact degree \(2r-1\)** and leading coefficient \(2r/r!\): its \(j=0\) term is \(A_r(n+1)-A_r(n)\), and all other terms have degree at most \(2r-2\). So just **\(2r\) consecutive exact values** from \(N=\max(m,2r-1)\) determine the whole ray. Nonnegative forward differences at \(N\) certify that ray; a negative forward difference alone does not.
