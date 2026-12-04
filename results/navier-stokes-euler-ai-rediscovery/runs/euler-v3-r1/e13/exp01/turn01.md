REPORT:

Neither `answer_P` nor `answer_notP` is proved. The signed flux identity gives a genuine cost for each first passage, but that cost can be paid by transfers between adjacent bands in **disjoint intervals of summable length**. The interaction left uncontrolled is two comparable-frequency velocity modes feeding a third mode just above the cutoff. Its sign can be positive even for smooth, divergence-free Schwartz fields on \(\mathbb R^3\).

**Signed passage identity.** Work on the classical, energy-conserving branch before a putative singular time \(T\). Let \(S_\lambda\) have a real even smooth multiplier, equal to one near zero and vanishing below the detected band’s lower edge. Write \(a_\lambda\) for its squared multiplier. Then
\[
H_\lambda=\tfrac12(\|u\|_2^2-\|S_\lambda u\|_2^2),\qquad
\dot H_\lambda=\Pi_\lambda
=-\int \nabla S_\lambda u:
 \big[S_\lambda(u\otimes u)-S_\lambda u\otimes S_\lambda u\big].
\]
This follows by testing the filtered equation with \(S_\lambda u\); its pressure pairing and resolved self-advection pairing both vanish. Detection gives \(H_\lambda\ge h=c^2/(C\delta^2\lambda^5)\) somewhere in the window, absorbing the filter constants into \(C\). Already three initial derivatives in \(L^2\) give \(H_\lambda(0)=O(\lambda^{-6})=o(h)\) for bounded \(\delta\). Thus, for large \(\lambda\), if \(b\) is the first crossing of \(h\) and \(a\) the last crossing of \(h/2\) before \(b\), then \(\int_a^b\Pi_\lambda\,dt=h/2\).

**What cancels.** Since \(\Pi_\lambda=\langle S_\lambda^2u,(u\cdot\nabla)u\rangle\), its Fourier integral over \(p+q+k=0\) has symmetrized integrand, up to Fourier normalization,
\[
\tfrac12\operatorname{Re}\!\left[
 i(\widehat u(p)\cdot q)(\widehat u(q)\cdot\widehat u(k))
 \big(a_\lambda(k)-a_\lambda(q)\big)\right].
\]
Indeed, exchanging \(q,k\) negates \(\widehat u(p)\cdot q\) by incompressibility. Uniform advection (\(p=0\)) therefore cancels exactly. If \(|p|\ll |q|\), a nonzero multiplier difference requires \(|q|\asymp\lambda\) and costs at most \(C|p|/\lambda\). If \(q\) or \(k\) is smallest, use \(\widehat u(p)\cdot q=-\widehat u(p)\cdot k\) directly.

Consequently, for three dyadic input radii \(L\le R\asymp N\), with velocity \(L^2\) norms \(e_L,e_R,e_N\), the absolute contribution is at most
\[
C L^{5/2}e_L e_R e_N,\qquad L\lesssim\lambda,\quad N\gtrsim\lambda.
\]
Here \(L\) comes from the preceding cancellation and \(L^{3/2}\) from putting the smallest Fourier block in \(L^1\). On the envelope \(e_K\le A K^{-3/2}\), the sum is \(O(A^3\lambda^{-2})\): the low-radius sum is bounded by \(A\sum_{L\lesssim\lambda}L\), and the high-radius sum by \(A^2\sum_{N\gtrsim\lambda}N^{-3}\). Restricting to \(L\le\eta\lambda\) gains a factor \(O(\eta)\). Thus even removing distant advection does not improve the power of \(\lambda\) for the adjacent bands.

**A compatible passage history.** Set \(T=1\), \(\lambda_n=2^n\), \(\delta_n=2^{-n}\), and \(d=c^2/C\), so \(h_n=d\lambda_n^{-3}\). Take a smooth \(f\) equal to zero on \((-\infty,0]\), strictly increasing on \((0,1)\), and equal to one on \([1,\infty)\). Define scalar tail and band energies by
\[
H_0=A^2,\qquad
H_n(t)=A^2\lambda_n^{-3}
 f\!\left(\frac{t-(1-2\delta_n)}{\delta_n}\right)^2\quad(n\ge1),
 \qquad B_n=H_n-H_{n+1}.
\]
Initially all energy is in \(B_0\). The bands remain nonnegative and telescope to the same total \(A^2\). On \(I_n=[1-2\delta_n,1-\delta_n]\), writing \(s\) for the argument of \(f\), only \(B_{n-1}\) and \(B_n\) exchange energy:
\[
B_{n-1}=A^2\lambda_n^{-3}(8-f(s)^2),\qquad
B_n=A^2\lambda_n^{-3}f(s)^2,
\]
\[
\dot H_n=
\frac{2f'(s)}{A(8-f(s)^2)}
\,\lambda_n^{5/2}B_{n-1}\sqrt{B_n}.
\]
The transfer is positive and its coefficient is at most \(2\|f'\|_\infty/(7A)\), uniformly in \(n\). One fixed \(A\) therefore suffices for any fixed positive adjacent-band transfer coefficient. For \(A^2>d\), both crossings occur inside \(I_n\), and the signed transfer between them is exactly \(h_n/2\). The \(I_n\) have disjoint interiors and \(\sum_{n\ge1}|I_n|=1\); there is no double counting. Throughout the subsequent detection window \(B_n\ge(7/8)A^2\lambda_n^{-3}\). Hence \(\delta_n\lambda_n^{5/2}\sqrt{B_n}\ge\sqrt{7/8}\,A\): Bernstein permits the required charge there, though it does not imply detection.

**Why the adjacent signed term survives.** In cutoff units take \(p=(3/5,0,0)\), \(q=(0,4/5,0)\), with the filter passing both parents and killing \(p+q\), of length one. The parent \(e_2\cos(p\cdot x)\) acting by negative advection on \(e_3\cos(q\cdot x)\) produces \(+(2/5)e_3\sin((p+q)\cdot x)\) at the sum frequency; the reverse parent advection is zero. Reversing the child’s sign reverses the flux without changing any band energy. This sign test also works in \(\mathbb R^3\): replace the six Fourier atoms by translates of the same sufficiently narrow nonnegative even smooth bump, positive at zero, and project the polarizations onto \(\xi^\perp\). Only the indicated resonant triples and their permutations contribute. After division by the common positive triple-bump integral, their coefficients converge to the plane-wave coefficients by continuity of the projections away from zero. The resulting fields are real, Schwartz, and solenoidal. \(L^2\)-normalized dilation multiplies this flux by exactly \(\lambda^{5/2}\).

The scalar history is **not an Euler solution**. The packet calculation realizes the signed interaction at one scale, not its succession along one solution. What fails is the inference from a positive signed passage integral to a nonsummable delay: even after uniform advection cancels, each next band can retain only one eighth of the previous tail and pay its passage cost in time \(O(2^{-n})\). Ruling this out would require a constraint on the relative phases of successive Euler triads over time, not just their signs and magnitudes at an individual cutoff.
