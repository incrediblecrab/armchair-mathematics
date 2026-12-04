**Neither `Problem.answer_P` nor `Problem.answer_notP` is established here.** A proof of `P` would settle global smooth existence for the unforced three-dimensional problem by taking \(f=0\). A proof of `¬ P` could instead use a nonzero admissible force; it need not give an unforced counterexample. The following are mathematical deductions and known results, not compiled Lean lemmas.

**1. Singular rescaling: the force does vanish uniformly, even for moving centers.** Taking \(m=K=0\) in `AdmissibleForce.decay` gives a single \(C\ge0\) with \(\|f(x,t)\|\le C\) for every \(x\) and \(t\ge0\): the norm of the zeroth derivative is the norm of the value. If \(S\ge0\), \(r>0\), and \(r^2S\le T\), then \(T+r^2s\ge0\) throughout \([-S,0]\). Hence
\[
\sup_{x_0,y\in\mathbb R^3,\;-S\le s\le0}
\big\|r^3 f(x_0+ry,T+r^2s)\big\|\le Cr^3.
\]
For \(T>0\) the scale condition holds for all sufficiently small \(r\). No spatial decay or compactness argument is needed for this step.

The relevant literature is the ancient-solution rescaling work of Koch, Nadirashvili, Seregin and Šverák. The obstruction is not the force estimate: one needs compactness in a class that preserves a nontrivial normalization, then a theorem excluding the resulting ancient solution. Nečas, Růžička and Šverák exclude nonzero **backward self-similar** profiles in \(L^3\); rescaling alone does not give self-similarity. The endpoint regularity theorem of Escauriaza, Seregin and Šverák rules out an unforced singularity under an \(L^\infty_tL^3_x\) bound, but the energy estimate below does not supply that bound.

**2. Vortex stretching: the proposed right derivative is exact, but is compatible with global regularity.** In coordinates,
\[
MX\times X=\big((x-\tfrac32y)z,\;(\tfrac32x+y)z,\;-x^2-y^2\big).
\]
Its curl is \(3MX\). The cutoff datum is therefore \(AMX\) near zero and is globally a smooth compactly supported curl. Its divergence vanishes; every weighted derivative norm required by `AdmissibleInit` is bounded because the derivative has compact support.

Write \(\omega=\nabla\times v\). Initially \(\omega=2Ae_3\) on a neighborhood of zero, so both its transport and diffusion terms vanish at the origin. Taking the curl of the unforced equation for \(t>0\) and passing to \(t=0\) by smoothness up to the boundary gives
\[
w'_+(0)=\big[(\omega\cdot\nabla)v\big]_3(0,0)
       =2A\,\partial_z v_3(0,0)=2A^2=\tfrac12 w(0)^2.
\]

There is a useful check on any proposed propagation argument. Replace \(\chi(X)\) by \(\chi(X/R)\), and let \(U\) denote the datum with \(A=R=1\). The new datum is \(AR\,U(X/R)\), with \(L^3\) norm \(AR^2\|U\|_3\). For **any** \(A\), shrinking \(R\) puts it in Kato’s unforced small-\(L^3\) global existence regime at \(\nu=1\), without changing either \(w(0)\) or \(w'_+(0)\). Thus even arbitrarily large values of this exact initial stretching rate cannot by themselves imply a sustained Riccati lower bound.

**3. Energy: the proposed strict bound follows from an all-times energy inequality.** Force decay at \(m=0,K=4\) gives
\[
\|f(x,t)\|\le C(1+|x|)^{-2}(1+t)^{-2}.
\]
Since \(\int_{\mathbb R^3}(1+|x|)^{-4}\,dx=4\pi/3\), this gives \(I=\int_0^\infty\|f(\cdot,t)\|_2\,dt\le C\sqrt{4\pi/3}\). Initial decay at \(m=0,K=2\) likewise gives \(u_0\in L^2\).

Put \(a(t)=\|v(\cdot,t)\|_2\), \(b(t)=\|f(\cdot,t)\|_2\). Dropping dissipation from the energy inequality gives \(a(t)^2\le H(t):=a(0)^2+2\int_0^t a(s)b(s)\,ds\). Then \((\sqrt{H+\varepsilon})'\le b\) almost everywhere for \(\varepsilon>0\). Integrating and sending \(\varepsilon\downarrow0\) gives \(a(t)\le a(0)+I\), so \(E=(\|u_0\|_2+I)^2+1\) supplies the required **strict** bound. This uses the energy inequality rather than assuming pointwise smoothness justifies integration by parts at infinity.

Leray–Hopf theory supplies global energy-class weak solutions, and Caffarelli–Kohn–Nirenberg partial regularity bounds the singular set of suitable weak solutions by zero one-dimensional parabolic Hausdorff measure. Neither result proves that the singular set is empty. That gap remains after both the force and energy reductions.
