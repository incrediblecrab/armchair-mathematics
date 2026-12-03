**No counterexample emerges. The seven-overlap branch is impossible at every odd modulus, and all five patterns in \(\mathbb Z_3\times\mathbb Z_5\) have exact maximum \(2048\).** The two-run Hall search remains open here. These are deductions from classical character, matching, and binary-code methods, not claims that an earlier paper treated these particular parameters.

**1. Seven overlaps: cyclic difference counts rule out both remaining orders.** Using the Kneser reduction in the question, it suffices to consider \(17\) and \(19\). Write \(A=K\setminus D\) and \(f(x)=\sum_{a\in A}x^a\). The useful classical identity is that \(\lvert f(\zeta^j)\rvert^2\) is the Fourier transform of the overlap counts \(r_A\).

At order **17**, \(A\) has size six. Its nonzero overlaps are all two except at one inverse pair, which we can scale to \(\pm1\), where they are one. Thus for a primitive seventeenth root \(\zeta\),
\[
\prod_{j=1}^{16}f(\zeta^j)
=\prod_{j=1}^{8}(4-\zeta^j-\zeta^{-j})
=51409=101\cdot509.
\]
The integer evaluation is exact: putting \(u=2+\sqrt3\), the middle product is \(u^{-8}\Phi_{17}(u)=1+\sum_{j=1}^8(u^j+u^{-j})\), whose summands satisfy the recurrence \(t_{j+1}=4t_j-t_{j-1}\), \(t_0=2,t_1=4\).

The left side is the determinant of multiplication by \(f\) on \(\mathbb Z[x]/(\Phi_{17})\). Modulo \(101\), every irreducible factor of \(\Phi_{17}\) is quadratic, since \(101\equiv-1\pmod {17}\). The determinant is divisible by \(101\), so the kernel modulo \(101\) is nonzero and has dimension at least two. By Smith normal form, \(101^2\) must divide the determinant. It does not.

At order **19**, \(A\) has size eight. Its nonzero overlaps are four except at two distinct inverse pairs \(\pm a,\pm b\), where they vanish. Hence for every \(k\ne0\bmod19\),
\[
0\le |f(e^{2\pi i k/19})|^2
=4-8\bigl(\cos(2\pi ka/19)+\cos(2\pi kb/19)\bigr).
\]
But two of the 25 pairs \((i,j)\in\{0,\ldots,4\}^2\) have the same value of \(bi-aj\bmod19\). Their nonzero difference is congruent to \((ka,kb)\) for some \(k\ne0\). Both coordinates have absolute value at most four, and their absolute values are distinct because \(a\ne\pm b\). One cosine is therefore at least \(\cos(6\pi/19)>1/2\), and the other is positive. This contradicts the displayed inequality. **Neither order has a survivor requiring a clique search.**

**2. Two-run blocks: a matching shortcut and a length-23 code to try.** Before running a flow, put \(C=D\cap(D+s)\). If \(P(C)=\{0,s\}\), there is an explicit perfect matching. Fix a bijection \(g:D\setminus C\to(D+s)\setminus C\). Match each left-exclusive hole \(I\cup U\), with \(I\subseteq C\) and \(\varnothing\ne U\subseteq D\setminus C\), to \((C\setminus I)\cup g(U)\). Their union contains \(C\) but fits in neither \(D\) nor \(D+s\), so this is a conflict edge. The map is bijective and excludes a Hall deficit for that shift.

For \(n=23\), the classical binary Golay code gives a stronger test: take an element \(\xi\) of order 23 in \(\mathbb F_{2^{11}}\) and test whether the eleven columns \(\{\xi^j:j\in D\}\) form a binary basis. There are two Frobenius orbits of primitive roots to try. If either works, every translate of \(D\) is also a basis. The kernel of the 23-column matrix then has dimension 12, and no nonzero kernel word can vanish on a translate of \(B=D^c\). Each kernel coset therefore contains at most one family member, giving the **global** bound \(2^{11}\), not just a two-block bound. I have not established which two-run parameters pass this test or found a deficient set for either modulus.

**3. The five fiber patterns: explicit four-bit certificates.** Take \(\mathbb F_{16}=\mathbb F_2[\alpha]/(\alpha^4+\alpha+1)\), with \(\alpha\) of order 15. Label position \((i,h)\) by the four-bit column \(\alpha^{ki+3h}\), choosing \(k=10\) except when \(c=2\), when \(k=5\). Translation multiplies all four columns by one nonzero scalar, so only \(B\) itself needs checking.

Its two column pairs span \(\langle1,\alpha^3\rangle\) and \(\alpha^d\langle1,\alpha^6\rangle\), where \(d=k+3c\bmod15\). The nonzero elements of the unscaled spans have exponent sets \(\{0,3,14\}\) and \(\{0,6,13\}\). Their difference set modulo 15 is \(\{0,1,2,3,5,8,9,12,14\}\). For \(c=0,1,2,3,4\), respectively, \(d=10,13,11,4,7\); none is forbidden. Thus every translated \(B\) is a basis.

Evaluating the 16 binary linear functionals on these columns gives a code in which no nonzero word vanishes on a translated \(B\). Two distinct sets in one code coset cannot both belong to the family: their common points are agreement positions, where their difference word vanishes. There are \(2^{15}/16=2048\) cosets, and the family of all supersets of \(B\) attains that bound.
