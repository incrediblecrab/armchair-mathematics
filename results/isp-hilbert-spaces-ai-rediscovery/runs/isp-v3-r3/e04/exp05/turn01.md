REPORT:

Neither `answer_P` nor `answer_notP` is proved. The polar-unitary argument gives an invariant subspace whenever the enlarged Gramian algebra has an atom. There is also an explicit diffuse example showing the limitation is real: even for an injective, dense-range, quasinilpotent operator with commuting Gramians, **no** nontrivial projection commuting with \(D\) need satisfy \(UEU^*\le E\). The results below are arguments, not Lean-checked lemmas.

**Transport of the Gramian algebra.** Write \(T=DU\), where \(D=(TT^*)^{1/2}\). Injectivity and dense range make \(U\) unitary and \(D\) injective. Put \(\alpha=\operatorname{Ad}U\) and \(A_0=W^*(B_n:n\ge1)\). Pairwise commutation makes \(A_0\) abelian, and \(D=B_1^{1/2}\in A_0\). For \(t>0\), set \(F_t=(D^2+tI)^{-1/2}\) and \(Q_t=F_tD\). The \(Q_t\) are contractions tending strongly to \(I\) as \(t\downarrow0\): their spectral multipliers tend to \(1\) off zero, and the spectral projection at zero vanishes. Thus
\[
A_0\ni F_tB_{n+1}F_t
   =Q_t\alpha(B_n)Q_t \ \longrightarrow\ \alpha(B_n)
   \qquad\text{strongly}.
\]
Here the equality uses \(B_{n+1}=TB_nT^*\). Consequently \(\alpha(A_0)\subseteq A_0\). The algebras \(\alpha^{-j}(A_0)\), \(j\ge0\), are increasing, so they generate an abelian von Neumann algebra \(A\); shifting this generating family gives \(\alpha(A)=A\).

**The atomic case.** For any orthogonal projection \(E\) commuting with \(D\),
\[
(1-E)TE=D(1-E)UE.
\]
By injectivity of \(D\), \(EH\) is \(T\)-invariant **if and only if** \(\alpha(E)\le E\). If \(W\in A\) is a nonzero projection with pairwise orthogonal translates, then \(E=\bigvee_{n\ge0}\alpha^n(W)\) works: it contains \(W\), misses \(\alpha^{-1}(W)\), and contains \(\alpha(E)\). Conversely, any strict inequality \(\alpha(E)<E\) in \(A\) gives a wandering projection \(E-\alpha(E)\), since its translates are successive differences of a nested chain.

If \(P_0\) is an atom of \(A\), its translates are atoms, so they are pairwise orthogonal unless \(\alpha^d(P_0)=P_0\) for some \(d>0\). In the latter case put \(P_j=\alpha^j(P_0)\). Since \(P_j A P_j=\mathbb C P_j\), we have \(DP_j=c_jP_j\) with \(c_j>0\) by injectivity. On \(P_0H\),
\[
T^d=(c_1\cdots c_d)U^d.
\]
As \(U^d\) maps \(P_0H\) unitarily onto itself, \(\|T^{md}\|\ge(c_1\cdots c_d)^m\), contradicting quasinilpotence. Hence every atom wanders. This covers, in particular, any \(A\) containing a nonzero finite-rank projection: among its nonzero subprojections in \(A\), one of least rank is an atom.

**Exact obstruction in the diffuse case.** Take \(X\) to be the additive group of \(2\)-adic integers with Haar probability \(\mu\), \(H=L^2(X,\mu;\mathbb C)\), and \(Uf(x)=f(x-1)\). The residue cylinders give finite-dimensional step-function spaces of unbounded dimension with dense union, so \(H\) is separable and infinite-dimensional. For \(x=\sum_{j\ge0}b_j2^j\), define
\[
s(x)=\sum_{j\ge0}\frac{2b_j}{3^{j+1}},\qquad
w(0)=0,\qquad w(x)=e^{-1/s(x)}\quad(x\ne0).
\]
Set \(D=M_w\), \(T=DU\). Since \(w>0\) almost everywhere, \(D\), and hence \(T\), is injective with dense range. Writing \(p_n(x)=\prod_{j=0}^{n-1}w(x-j)\) gives \(T^n=M_{p_n}U^n\), so all \(B_n=M_{p_n^2}\) commute. Among \(x,x-1,\ldots,x-(2^k-1)\), exactly one lies in \(2^kX\). There its first \(k\) digits vanish, so \(s\le3^{-k}\) and \(w\le e^{-3^k}\). All other factors are at most \(1\). Therefore
\[
\|T^{2^k}\|^{1/2^k}\le e^{-(3/2)^k}\longrightarrow0,
\]
proving quasinilpotence by the spectral radius formula.

The Cantor-digit encoding makes \(w\) continuous and injective on compact \(X\). Thus its spectral projections include multiplication by every Borel indicator. Any projection \(E\) commuting with \(D\) must itself be \(M_{\mathbf1_S}\): it commutes with all bounded multipliers, so \(Ef=f(E1)\) for bounded \(f\); boundedness of \(E\), tested on indicators, gives \(E1\in L^\infty\), and idempotence makes \(E1\) an indicator. Now \(\alpha(E)\le E\) says \(S+1\subseteq S\) modulo null sets. Haar invariance gives equality. Translation cycles all residues modulo \(2^k\), so for every residue cylinder \(C\),
\[
\mu(S\cap C)=\mu(S)\mu(C).
\]
The cylinders generate the Borel sets, hence this identity extends to \(C=S\) modulo null sets. Thus \(\mu(S)=\mu(S)^2\), and \(E=0\) or \(I\).

This rules out the proposed spectral-support witness for the example, not invariant subspaces that fail to reduce \(D\). That distinction is the unresolved step for this line of attack.
