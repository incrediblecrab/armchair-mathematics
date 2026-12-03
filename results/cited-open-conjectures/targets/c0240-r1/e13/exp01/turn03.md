REPORT:

**The equivariant rank hypothesis holds for every overlap-heavy ten-point host in \(\mathbb Z/27\).** All 7,634 affine classes, representing 3,665,466 labeled hosts, admit certificates with \(u=4,\ v=3\). The class counts at maximum overlap \(6,7,8,9\) were respectively \(6,438,\ 1,111,\ 74,\ 11\). All 206,118 translates of the representatives had binary rank ten.

The seeded search certified 7,633 classes. The sole remaining representative was \(D=\{0,2,3,6,11,12,15,18,20,21\}\). Its nine packed columns at positions \(0,\ldots,8\) are
\[
(84,328,284,229,905,573,214,842,318).
\]
The low four bits encode \(a_j\); the upper six bits encode three \(\mathbb F_4\) digits using \(0,1,\omega,\omega^2\) for \(0,1,2,3\). At \(j+9r\), multiply those digits by \(\omega^r\) and leave the low bits fixed. Direct enumeration gave **1,024 distinct subset XORs on each of the 27 translates**. The certificates transfer under affine maps; if a multiplier reverses the order-three action, conjugating the \(\mathbb F_4\) digits restores multiplication by \(\omega\).

**No counterexample exists in the tested class.** For two distinct compatible omissions, their union lies in one translate of \(D\), so independence there forces their column XORs to differ. Thus the family has at most 1,024 members, attained by all omissions inside one host. The exact maximum density is \(1024/2^{27}=2^{-17}=2^{-|B|}\). Together with the supplied overlap-at-most-five bound, this settles every ten-point \(D\) at order 27, not the general conjecture.
