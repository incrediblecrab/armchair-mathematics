I don’t know a pre-2026 construction that gives both receivers a strict advantage. The closest literature match is an economical qubit cloner. It gives a useful check on the proposed channel, but not a no-sharing theorem.

1. **Interior anisotropy (\(n=4,6\)): use real-algebraic sign determination.** Basu, Pollack and Roy’s *Algorithms in Real Algebraic Geometry* covers the relevant Sturm and sign-determination methods. There is a simplification at the proposed interior critical point: if \(p,C,D>0\) and \(\tau_*=(D-B)/C>0\), then
   \[
   R(\tau_*)^2=D\left(p+\frac{C^2}{D-B}\right).
   \]
   Thus the strict crossing test there is just \(D[p(D-B)+C^2]>\beta^2(D-B)\), with no radical and no sign ambiguity because \(D-B>0\). The active-atom, \(u\), and strict Jensen conditions must hold at the **same** \(r\). Constant pieces (\(p=0\)) and feasible endpoints need separate treatment. The log’s \(D\) and Jensen filter are not supplied here, so this reduction is not a small-case certificate.

2. **Fixed-\(\tau\) test: use the Huber loss to check the original function directly.** For \(t>0\), \(f_t\) is the scaled Huber loss (Huber, 1964) plus \(t/2\). Its useful identity here is \(2t(f_t(z)-|z|)=(t-|z|)_+^2\). Consequently the sign to certify is exactly the sign of
   \[
   2\tau\left(\sum_j w_j|z_j|-\beta\right)
      +\sum_j w_j(\tau-|z_j|)_+^2.
   \]
   With fixed binomial weights, affine \(z_j(r)\), and quadratic \(\tau(r)>0\), this is at most quartic between roots of \(z_j=0\) and \(z_j=\pm\tau\). Sturm isolation over \(\mathbb Q(\sqrt n)\) therefore gives an independent check on any interval where the tangent bound fails. At \(\tau=0\), compare the absolute-value expectation itself.

3. **Six noncoplanar readouts: combine economical cloning with the RAC signed-sum construction.** At \(q=1/2\) the proposed \(V\) is the symmetric Niu–Griffiths economical copier (1999). Away from that point, the marginal’s \((A,B,AB)\) matches the canonical qubit-channel form studied by Ruskai, Szarek and Werner (2002). Ambainis, Leung, Mančinska and Ozols, *Quantum Random Access Codes with Shared Randomness* (2008), is a source for the Bloch-vector signed-sum method, not for a two-receiver conclusion. Here, writing \((X_s,Y_s,Z_s)=\sum_j s_j o_j\), each radicand is
   \[
   h_s=qX_s^2+(1-q)Y_s^2+q(1-q)Z_s^2.
   \]
   It is rational on the entire proposed grid. A strict crossing can therefore be certified with just 32 rational lower bounds \(L_s\ge0\) satisfying \(L_s^2\le h_s\) and \(\sum_s L_s>60\).

One family can be **excluded exactly** without a grid search: the six axes through opposite vertices of a regular icosahedron, or any six unit readouts with \(\sum_j o_j o_j^\mathsf T=2I\). Independence of the signs gives \(F^2\le\mathbb E_s h_s=2[1+q(1-q)]\le5/2<(15/8)^2\). Thus these highly symmetric noncoplanar readouts cannot cross; the proposed *clustered* readouts are a genuinely different test.
