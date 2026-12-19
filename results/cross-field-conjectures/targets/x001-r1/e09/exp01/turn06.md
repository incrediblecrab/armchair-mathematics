REPORT:

No counterexample. Indefinite cores can attain \(\|U^TMV\|_F=\beta_C\) exactly, but the negative eigenvalue alone does not give a route past equality. In fact, for the two-direction settings below, **every core attaining projected equality decomposes into CHSH blocks** and is safe for all unit settings, including perturbations into rank three.

**Computational results.** For \(k=5,\ldots,9\), all 240 unrestricted fixed-setting LPs had exact dual upper bounds strictly below \(B=1\). Every recovered optimizer used only two core indices. Forcing both \(q^TRq\le-1/32\) and \(\operatorname{tr}R\le2/5\) produced larger, genuinely indefinite cores. All 420 completed LPs for \(k=5,6,7\) still certified \(P<1\), where \(P\) is the auxiliary-optimized projection. Their largest certified upper bound on the fraction of the gap closed was
\[
\frac{P-W_{11}}{1-W_{11}}\le
\frac{8263239980813}{8796093022208}<0.940.
\]
The forced search stopped at \(k=8\) on a failed rational reconstruction; this bound does not cover \(k=8,9\). Separately, setting reoptimization from 1,800 starts on 30 exactly ternary-nonnegative indefinite cores found no violation. Those starts are not global upper bounds.

**Explicit indefinite equality example.** Take \(k=5\), with groups \(G=\{1,2\}\) and \(J=\{3,4,5\}\). On each of the six cross-group edges set \(w^+=1,w^-=0\); all other weights vanish. Set \(R_{ii}=6\) on \(G\), zero on \(J\), and \(R_{ij}=R_{ji}=1\) on the six edges. Then
\[
d^TRd=2\sum_{i\in G,j\in J}d_i(d_i+d_j)\ge0
\]
for every ternary \(d\), yet \(q=(1,1,-2,-2,-2)\) gives \(q^TRq=-12\). The classical formula gives \(\beta_C=B=24\).

Drop the zero auxiliaries, leaving an \(11\times11\) matrix. Set \(u_i=e_1\) on \(G\), \(u_i=e_2\) on \(J\), and \(v_i=(4,3)/5\) on \(G\), \(v_i=(4,-3)/5\) on \(J\). Every auxiliary Alice row is \(e_2\); every auxiliary Bob row is \((4,-3)/5\). Each edge contributes \(\operatorname{diag}(16/5,12/5)\), so
\[
U^TMV=\operatorname{diag}(96/5,72/5),\qquad
\|U^TMV\|_F^2=576=\beta_C^2.
\]

**Why this equality cannot be perturbed into a violation.** More generally, fix \(W=\operatorname{diag}(c,s)\), \(c,s>0\), \(c^2+s^2=1\). Allow any number of core indices, with \(u_i\in\{e_1,e_2\}\) and \(v_i=z_i(c,b_i s)\), \(z_i,b_i\in\{\pm1\}\). Use the following distribution on core signs \(S,T\):

- With probability \(c^2\), set \(T_i=z_i\), fix \(S_i=1\) on the \(e_1\) class, and choose independent fair signs on the \(e_2\) class.
- With probability \(s^2\), set \(T_i=z_i b_i\), fix \(S_i=1\) on the \(e_2\) class, and choose independent fair signs on the \(e_1\) class.

Then \(\mathbb E[S_iT_j]=u_i^TWv_j\). The expected absolute sign differences dominate the corresponding auxiliary lengths on both sides: for different Alice classes both are \(1\); for different Bob types the lengths are exactly \(2c^2\) or \(2s^2\); identical Bob types up to sign give either zero or the upper bound \(2\). Crucially, for distinct indices in the **same Alice class**, domination is strict for either edge sign: the expected difference and sum are \(1-\gamma^2>0\) and \(1+\gamma^2>2\gamma\), where \(\gamma=c\) or \(s\). Thus projected equality forces all surviving edges to cross Alice classes. It also forces \(d^TRd=0\) on every outcome of the distribution, since the optimized classical score is \(B-2d^TRd\), \(d=(S-T)/2\).

Call an index *bad* if \(T_i=-1\) in the branch where its Alice class is fixed. Set all free \(d_i=0\) in that branch. Equality gives zero diagonal on every bad index, since there are no within-class edges. The two-coordinate ternary tests then give zero couplings between bad indices. Next, turn on just one free \(d_i=-T_i\). Equality gives
\[
R_{ii}=2T_i\sum_{j\ {\rm bad\ in\ the\ opposite\ class}}R_{ij}.
\]
The ternary test choosing those bad signs separately gives \(R_{ii}\ge2\sum_j|R_{ij}|\) over the same neighbors, so equality holds in this latter bound. Finally, two good indices in opposite classes have disjoint sets of bad neighbors. Choose the bad signs to cancel both diagonal costs simultaneously. Testing both relative signs of the good pair forces its coupling to vanish.

Consequently every nonzero residual edge is funded by exactly \(2|R_{ij}|\) of diagonal at its good endpoint. Such a single-edge gadget is the sum of a CHSH block and its transpose; balanced \(w^+,w^-\) likewise split into two CHSH blocks. Their classical bounds add to \(B\), and the Frobenius triangle inequality bounds the sum by \(B\) for **arbitrary** settings.

This rules out the entire projected equality face for these collapsed settings, not just its sampled vertices. The indefinite-core search looks unpromising there; neither the argument nor the finite LPs settle general unequal settings or Eq. (20).
