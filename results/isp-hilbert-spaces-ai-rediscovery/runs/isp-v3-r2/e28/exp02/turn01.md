REPORT:

**Neither `answer_P` nor `answer_notP` is proved. I found an obstruction to the proposed finite shell-energy test:** for the ternary \(W\), there is a fixed nonzero Haar pin for which **every finite moment horizon is exactly feasible**. The witnesses are unit vectors in the original \(L^2(\mathbb Z_3)\), not just solutions of a relaxed Gram problem.

Write \(E_d\) for conditional expectation onto residues modulo \(d\). For every \(d=3^m\ge3\), the construction below gives \(h\perp1\), \(\|h\|=1\), with
\[
\langle W^n(1+h),1-h\rangle=0\quad(0\le n\le d),
\qquad E_3h=(-1/3,-1/3,2/3).
\]
Thus the coefficient at the normalized Haar vector \((-1,-1,2)/\sqrt2\) is **\(\sqrt2/3\)**, independently of the horizon. The squared shell energies of these witnesses satisfy
\[
\|E_3h\|^2=2/9,\qquad
\|(E_9-E_3)h\|^2\le 1/150,\qquad
\|(E_{27}-E_9)h\|^2\le \frac{50}{729\cdot16385^2},
\]
whenever the indicated resolution is at most \(d\).

**Exact treatment of the carry.** Write \(a=j+db\), \(0\le j<d\), so the Hilbert space is a normalized \(d\)-site space with fiber \(L^2(\mathbb Z_3)\). The resolved edges \(j\to j+1\) are scalar. The last edge is the operator \(C\) given by
\[
(Cu)(b+1)=v(b)u(b),\qquad v(b)=w(d-1+db).
\]
Put \(A=2^{-d}\) and \(c=\langle C1,1\rangle\). Then \(\|C\|=A\): \(|v|=A\) on residues \(0,1\bmod3\), and \(|v|\le 2^{-3d}\) on residue \(2\). In particular \(|c|\le(2+2^{-2d})A/3<A/\sqrt2\).

There is a four-dimensional fiber space \(F\) containing \(1\) with **compression of \(C\) exactly \(cI\)**. To see this, take \(R=\{b:b=0\bmod9\}\). For \(\phi\in L^2(R)\), place on \(b,b+1,b+2\), for \(b\in R\), the three values
\[
u_\phi=\big(\phi(b),\ k\,\operatorname{sgn}(v(b))\phi(b),\
\operatorname{sgn}(v(b)v(b+1))\phi(b)\big)
\]
and put zero elsewhere. The only internal edges are the first two, both of modulus \(A\). Thus
\[
\langle C u_\phi,u_\psi\rangle=2kA\langle\phi,\psi\rangle,\qquad
\langle u_\phi,u_\psi\rangle=(2+k^2)\langle\phi,\psi\rangle .
\]
Choose real \(k\in[-\sqrt2,\sqrt2]\) with \(2kA/(2+k^2)=c\), possible by the bound on \(c\). In this infinite-dimensional space of profiles choose three orthonormal vectors perpendicular to \(1,C1,C^*1\). Together with \(1\) they give \(F\).

Let \(V\) be the scalar \(d\)-site cyclic matrix with the resolved weights and last edge \(c\). For any isometry \(J:\mathbb C^4\to F\) onto \(F\), put \(J_d=I_d\otimes J\). Each path of length \(n\le d\) uses the carry at most once, so
\[
J_d^*W^nJ_d=V^n\otimes I_4\qquad(0\le n\le d).
\]
This distinction matters: compression need not preserve higher powers.

There is also an operator-norm estimate if the edge is discarded instead. For \(V_0\) the matrix with last edge zero and \(1\le n<d\),
\[
\|W^n-V_0^n\otimes I\|\le 2^{-2d/3}\|W^n\|.
\]
Indeed, only crossing paths remain. In the weight-exponent formula, every interval of \(n\) steps contains at least \(\lfloor n/3^i\rfloor\) multiples of \(3^i\) at each level \(i\). A crossing path contains one multiple of \(d\), rather than the baseline \(\lfloor n/d\rfloor=0\), adding \(2\cdot3^{m-1}=2d/3\) to the exponent relative to the stated power norm. Distinct starting residues have distinct output residues, so the maximum path bound is an operator-norm bound, without a small-measure assumption.

**Construction of the pinned witness.** On four copies of the \(d\)-site space, the subspace
\[
\mathcal M=\operatorname{graph}(4V)\oplus H_d\oplus0
\]
is invariant for \(V\otimes I_4\). Write \(P\) for its orthogonal projection. The first coordinate of the graph projection of \((1,0)\) is \(q=(I+16V^*V)^{-1}1\), by the normal equation for projection. Thus \(q_j=(1+16|V_{j+1,j}|^2)^{-1}\), with indices cyclic. It is \(1/5\) on residues \(0,1\bmod3\) and belongs to \([4/5,1]\) on residue \(2\).

Let \(D=\operatorname{avg}_{j=2\bmod3}q_j-1/5\), \(\mu=\operatorname{avg}_j q_j=1/5+D/3\), and set
\[
t=\frac1{2D},\qquad s=\frac12-t\mu,\qquad
v_0=(\sqrt t,0,\sqrt s,\sqrt{1-t-s}).
\]
Since \(3/5\le D\le4/5\), both \(\mu\le D\) and \(1-\mu\le D\), so the square roots exist and \(v_0\) is unit. For the constant section \(f_0(j)=v_0\), one has \(\|P f_0\|^2=t\mu+s=1/2\). Therefore \(\widetilde h=2P f_0-f_0\) is unit and perpendicular to \(f_0\). Its two legs have zero moments at every power of \(V\otimes I_4\), since they lie in \(\mathcal M\) and \(\mathcal M^\perp\), respectively. Choose \(Jv_0=1\). The compression identity proves that \(h=J_d\widetilde h\) has the claimed **exact** moments through \(d\) for \(W\).

The cylinder mean of \(h\) is
\[
g_j=(E_d h)_j=2(tq_j+s)-1=(q_j-\mu)/D.
\]
Averaging modulo \(3\) gives the claimed pin. The unresolved tail Gram matrix is explicitly
\[
G_{ij}=\langle\widetilde h_i-g_i v_0,\widetilde h_j-g_j v_0\rangle.
\]
It is positive semidefinite of rank at most three and has normalized trace \(1-\|g\|^2\); no tail energy has been set to zero.

For the shell calculations, at resolution \(9\) the conditional means of \(q\) on residues \(2,5,8\) are \(4/5,4/5,B\), respectively. Hence \(D=(1+B)/3\), and the added energy is
\[
\frac{2(B-4/5)^2}{27D^2}\le\frac1{150}
\]
using \(4/5\le B\le1\). At resolution \(27\) only residue \(8\bmod9\) splits nontrivially. Its three means are \(b,b,B'\), where \(b=(1+16\cdot2^{-18})^{-1}=16384/16385\) and \(b\le B'\le1\). The added energy is \(2(B'-b)^2/(81D^2)\), giving the stated bound. More generally,
\[
\|E_dh\|^2
=\frac29+\frac{\operatorname{Var}(q_j\mid j=2\bmod3)}{3D^2}
\le\frac29+\frac1{108}=\frac{25}{108},
\]
since the conditional values lie in an interval of length \(1/5\). Thus at least \(83/108\) of the squared norm of these witnesses remains beyond their growing cylinder resolution. They cannot have a strongly convergent subsequence: a strong unit limit would have squared norm at most \(25/108\) on every fixed cylinder resolution, hence also on their dense union.

**What this leaves of the quotient argument.** The infinite one-vector cut test is exact. For a balanced invariant \(M\), take \(h=2P_M1-1\); its two legs are \(2P_M1\) and \(2(I-P_M)1\). Conversely, given all moments, let \(M\) be the closed span of the forward orbit of \(1+h\). Then \(1-h\perp M\), so \(P_M1=(1+h)/2\) has squared norm \(1/2\).

If the cut is omitted, take a maximal chain of closed invariant subspaces. Its joins and meets belong to the chain by maximality. Projection mass at \(1\) preserves increasing joins because distance to the closure of a nested union is the infimum of the distances; orthogonal complementation gives the decreasing-meet assertion. The join \(L\) below the cut and meet \(U\) above it consequently have masses strictly below and strictly above \(1/2\), respectively, since equality would attain the cut. They are adjacent. On \(K=U\ominus L\) the explicit quotient operator is \(P_KW|_K\): any proper nonzero closed invariant \(N\subset K\) would insert \(L\oplus N\) into the chain. Under the polynomial-stripping property in the research log, \(K\) cannot be finite-dimensional, since its characteristic polynomial would give \(p(W)U\subset L\) and stripping would give \(U\subset L\). This proves the conditional counterexample reduction, not its missing hypothesis.

**Verdict:** a contradiction from finitely many moments forcing shell energy above one for *every* nonzero prefix pin is ruled out by the fixed pin above. The infinite cut is still undecided. A different target, compatible with these witnesses, would be to prove that every putative infinite witness retains a uniformly positive amount of energy beyond arbitrarily large resolutions; that would contradict norm convergence of its own cylinder projections.
