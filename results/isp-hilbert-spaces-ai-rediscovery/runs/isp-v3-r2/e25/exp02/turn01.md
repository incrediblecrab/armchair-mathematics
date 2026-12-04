REPORT: The cycle estimate survives a nonnormal extension in which the new feedback returns to a different earlier coordinate. But for this extension, **every successful decoder has exponentially large norm on the suffix** for an explicit family of unit inputs. The lower bound is not vacuous: a successful decoder exists for each input. Neither `answer_P` nor `answer_notP` is proved.

For the seed, diagonalize the \(L\)-cycle in its Fourier basis. Interpolation gives arbitrary values for \(p\) at its \(L\) distinct eigenvalues, so the polynomial orbit of \(v\) is exactly the coordinate space on its nonzero Fourier modes. If \(v\ne0\) occupies \(s\) consecutive sites, its Fourier coefficients are samples of a polynomial of degree at most \(s-1\), times a nonvanishing phase. Thus at most \(s-1\) vanish. Since \(e_0\) has squared mass \(1/L\) on each mode, its distance to the orbit is at most \(\sqrt{(s-1)/L}\).

**The extension.** Fix \(\varepsilon=1/8\) and a complex unit \(\lambda\) with \(0<|\eta|<1/8\), where \(\eta=\lambda-1\). Take even \(L\) and \(1\le b<L-1\). On \(\mathbb C^{L+b}\), use forward shifts except at two columns:
\[
T e_{L-1}=e_0+\eta e_L,\qquad T e_{L+b-1}=e_b.
\]
The first \(L\) columns, including the prescribed forward link \(\eta e_L\), are retained when appending the second feedback block. Their compression is the original cycle; retaining the literal terminal column \(e_{L-1}\mapsto e_0\) instead would preclude a forward link. The operators are uniformly bounded by \(3\) and nonnormal: \(\|T e_{L-1}\|>1=\|T^*e_{L-1}\|\).

Let \(U\) be the unitary cycle on basis \(h_0,\dots,h_{L-1}\) with wrap \(Uh_{L-1}=\lambda h_0\). Define
\[
Fh_j=\begin{cases}
e_j+\eta e_{L+j},&j<b,\\
\lambda e_j,&j\ge b .
\end{cases}
\]
Then \(TF=FU\): at \(j=b-1\) the two terms combine to \((1+\eta)e_b=\lambda e_b\), and at \(j=L-1\) the result is \(\lambda Fh_0\). All other columns shift directly. The images are orthogonal with norms at least one, so \(\|Fx\|\ge\|x\|\). Also \(\|Fh_0-e_0\|=|\eta|<\varepsilon\).

**Suffix lower bound.** Given \(N\) and \(s\ge1\), take \(n\ge\max(N,b)\) and \(m=n+s+1<L\), increasing \(L\) as needed. Choose \(|\alpha|=1\) so \(1-\alpha z\ne0\) on the spectrum of \(U\). Put
\[
B_s=\sqrt{\binom{2s}{s}},\qquad
w=B_s^{-1}U^n(I-\alpha U)^s h_0,\qquad v=Fw.
\]
There is no wrap in this expansion, so the binomial square-sum identity gives \(\|w\|=1\). On its support \(F\) merely multiplies coordinates by \(\lambda\); hence \(v\) is a unit vector in \((P_m-P_N)H\). Every Fourier coefficient of \(w\) is nonzero, so interpolation gives \(p(U)w=h_0\). This \(p\) achieves \(\|p(T)v-e_0\|=|\eta|\).

Now take **any** \(p\) achieving error less than \(\varepsilon\). The lower bound on \(F\) implies \(\|p(U)w-h_0\|<\varepsilon+|\eta|\). Let \(E\) project onto the eigenvalues \(z\) with \(|1-\alpha z|\le\sqrt2\). They comprise at least half the modes, since the eigenvalues occur in antipodal pairs. Consequently
\[
\frac1{\sqrt2}-\varepsilon-|\eta|
\le \|E p(U)w\|
\le \frac{2^{s/2}}{B_s}\,\|p(U)h_m\|.
\]
The upper bound follows from the formula for \(w\) on these modes and the identical Fourier magnitudes of \(h_0\) and \(h_m\). Crucially, \(Fh_m=\lambda e_m\) is a **unit suffix vector**. Testing on it gives
\[
\|p(T)(I-P_m)\|
\ge \|Fp(U)h_m\|
\ge \left(\frac1{\sqrt2}-\varepsilon-|\eta|\right)
       \frac{2^{s/2}}{\sqrt{2s+1}},
\]
using \(\binom{2s}{s}\ge 4^s/(2s+1)\).

Thus even with no missing Fourier mode and with \(L\) arbitrarily large relative to the input width, this extension cannot supply a stage-independent suffix bound. The obstruction is the surviving copy of the twisted cycle: the input is exponentially small on half its modes, while one unused suffix coordinate sees all of them. Later feedback could destroy that copy, so this rules out the tested extension strategy, not an arbitrary infinite Hessenberg completion.
