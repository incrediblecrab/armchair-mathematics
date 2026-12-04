REPORT:

The near-two-fiber estimate holds by a paper argument. For a degree-\(d\) pivot with \(\mathbb E s=2\) and \(\delta=\Pr[s=1]<1/64\), I obtain
\[
\boxed{\displaystyle \frac{W_k(g)}{\rho}\le \frac{8d}{\sqrt{k}}+10\delta.}
\]
In fact, for \(k>12d\), the first term can be replaced by \(8/\sqrt{k}\). The key is that if any affine pivot moment has more than ten nonzero slopes, that **one fixed pivot coordinate** decodes every good fiber. Otherwise, fixing at most \(10d\) variables makes the choice of separator constant. Neither `answer_P` nor `answer_notP` is proved; the result below is not Lean-verified.

**Moment identities.** Write \(x\) for the \(d\) pivot signs, \(y\) for the remaining signs, \(\chi(x)=\prod_j x_j\), and \(c\ne0\) for the pivot coefficient. Put
\[
w(x,y)=\frac{\chi(x)p(x,y)}{2^dc},\qquad
A_i=\sum_x w x_i,\qquad M_{ij}=\sum_x w x_ix_j.
\]
Then \(\sum_x w=1\): averaging \(\chi p\) over \(x\) extracts exactly \(c\). More generally, the moment indexed by \(T\) extracts terms with pivot part \([d]\setminus T\), so its degree in \(y\) is at most \(|T|\). In particular \(A_i\) is affine and \(M_{ij}\) has degree at most two.

Call a fiber bad if \(s>2\), and let \(\alpha\) be its probability. Since \(s\ge1\) and \(\mathbb E s=2\),
\[
\mathbb E(s-2)_+=\delta,\qquad \alpha\le\delta,\qquad
\mathbb E[s\,1_{\rm bad}]=2\alpha+\delta\le3\delta.
\]
On a good fiber, if \(A_i\notin\{-1,1\}\), each branch \(x_i=\sigma\) contains exactly one hit. Its weight is \((1+\sigma A_i)/2\), and its \(j\)-th sign is \((A_j+\sigma M_{ij})/(1+\sigma A_i)\). Hence, for both signs \(\sigma\),
\[
(1-A_i^2)\big[(A_j+\sigma M_{ij})^2-(1+\sigma A_i)^2\big]=0. \tag{1}
\]
This holds **everywhere**: the left side has cube degree at most six and is nonzero with probability less than \(2^{-6}\). A nonzero cube polynomial of degree \(r\) is nonzero with probability at least \(2^{-r}\), since after fixing the complement of a highest-degree monomial its coefficient survives, so at least one assignment on the monomial is nonzero.

**Case 1: every \(A_i\) has at most ten slopes.** Fix the union \(U\) of their variable supports, of size at most \(10d\). On each resulting slice all \(A_i=a_i\) are constants. If all \(a_i\) are signs, use the single candidate atom \(x=a\) with weight one. This is exact on good fibers: with at most two nonzero weights summing to one, a sign statistic can have mean \(+1\) or \(-1\) only if it equals that sign at every hit.

Otherwise choose one \(i\) with \(a_i\notin\{-1,1\}\) on this slice. Use the two atoms
\[
h_j^\sigma(y)=\frac{a_j+\sigma M_{ij}(y)}{1+\sigma a_i},
\qquad\text{with weights }(1+\sigma a_i)/2.
\]
By (1) their coordinates are signs everywhere on the slice, of degree at most two; \(h_i^\sigma=\sigma\) distinguishes the atoms. They are exact on good fibers.

Decode \(g=\operatorname{sgn}_0(p)\) by placing \(\operatorname{sgn}(c)\chi(x)\) times the ternary weight sign at each candidate, and zero elsewhere. Call this decoder \(D\). Each slice has decoder degree at most \(2d\), since the weight signs are constant there and
\[
\chi(x)1_{\{x=h(y)\}}=2^{-d}\prod_j(x_j+h_j(y)).
\]
Multiplying by the indicators of assignments to \(U\) and summing gives \(\deg D\le12d\). Thus the variable choice of separator costs degree, not a union bound on its error.

**Case 2: some fixed \(A_i\) has more than ten slopes.** Use the following cancellation fact in the cube function ring: if an affine \(L\) has \(t>2r\) nonzero slopes, \(\deg R\le r\), and \(LR=0\), then \(R=0\). To see this, if \(R\ne0\), fix the variables outside the slopes so that \(R\) remains nonzero, of degree \(s\le r\). On its top coefficients the degree-raising part of multiplication by \(L\) is the inclusion operator from \(s\)-sets to \((s+1)\)-sets, weighted by the added slope. Rescaling the coefficient at each set by the product of its slopes conjugates this to the unweighted raising operator \(V\). For its lowering adjoint \(V^*\), on level \(s\),
\[
V^*V-VV^*=(t-2s)I:
\]
exchanges of distinct elements cancel, and the diagonal counts are \(t-s\) and \(s\). Thus \(\|Vv\|^2=\|V^*v\|^2+(t-2s)\|v\|^2>0\) for nonzero \(v\), contradicting \(LR=0\).

Cancel \(1-A_i\) and \(1+A_i\) successively in (1); the respective remaining factors have degrees at most five and four. Subtracting and adding the resulting two square identities gives
\[
A_jM_{ij}=A_i,\qquad A_j^2+M_{ij}^2=1+A_i^2.
\]
Consequently \((A_j^2-1)(A_j^2-A_i^2)=0\), by multiplying the second identity by \(A_j^2\) and using the first.

* If \(A_j\) has more than six slopes, cancel \(A_j-1\) and \(A_j+1\) to obtain \(A_j^2=A_i^2\). At least one of \(A_j-A_i,A_j+A_i\) has more than two slopes, since their difference gives \(2A_i\) up to sign. Their product is zero, so cancellation forces the other to vanish. Thus \(A_j=\tau_j A_i\) for a fixed sign \(\tau_j\), and \(A_jM_{ij}=A_i\) gives \(M_{ij}=\tau_j\) by cancellation again.
* If \(A_j\) has at most six slopes, fix their variables. On any such slice where \(A_j^2\ne1\), the identity forces \(A_i^2=A_j^2\) constant. This is impossible: at least two nonzero slopes of \(A_i\) remain, and twice their product is a nonzero quadratic coefficient of its square. Thus \(A_j^2=1\) everywhere. An affine sign-valued function is constant or a signed coordinate, by the same quadratic-coefficient test and then its linear coefficient in the square.

The two candidate graphs are now fixed in form: set \(x_i=\sigma\), set \(x_j=\tau_j\sigma\) in the first class, and set \(x_j=A_j(y)\) in the second. On good fibers the first constraint follows from the sign-valued mean \(M_{ij}=\tau_j\) of \(x_ix_j\), and the second from the sign-valued mean of \(x_j\). Hence these graphs contain all good hits, with branch weights \((1+\sigma A_i)/2\). Decode as before. Each parity-weighted graph indicator has degree at most \(d\), since all its coordinate functions have degree at most one. Only the two ternary affine thresholds \(b_\sigma=\operatorname{sgn}_0(1+\sigma A_i)\) still need approximation.

**Tail and error.** For any ternary affine threshold \(b\), \(W_r(b)\le2\sqrt2/\sqrt r\) for integers \(r\ge1\). Here is a direct proof. Independently hash each variable to one of \(B=2r\) buckets and substitute \(y_\ell=\epsilon_\ell z_{h(\ell)}\) with independent uniform signs \(\epsilon_\ell\). The resulting \(F(z)\) is unate and bounded by one. For each coordinate its squared half-difference has expectation at most the expected absolute half-difference, which by unateness equals \(|\widehat F(\{j\})|\). Summing and applying Parseval and Cauchy–Schwarz gives
\[
\sum_T |T|\widehat F(T)^2\le\sqrt B.
\]
Averaging over \(\epsilon\) kills all cross terms between distinct original characters. Each surviving \(\widehat b(S)^2\) is weighted by the expected number of buckets hit oddly by \(S\), namely \(B[1-(1-2/B)^{|S|}]/2\), at least \(B/4\) for \(|S|\ge r\). This gives the claimed bound.

In Case 2, for \(k>d\), truncate each \(b_\sigma\) to degrees below \(r=k-d\). Multiplying by its parity-weighted graph indicator and summing gives degree below \(k\). The two graphs are disjoint, each occupying exactly \(2^{-d}\) of each fiber. Thus the squared approximation error is \(2^{-d}\sum_\sigma W_r(b_\sigma)\). Since \(\rho=2^{1-d}\), this gives \(W_k(D)/\rho\le2\sqrt2/\sqrt{k-d}\).

Finally, in both cases \(D=g\) on good fibers and \(D\) has at most two hits per fiber. From \((g-D)^2\le2(g^2+D^2)\),
\[
\|g-D\|_2^2\le 2^{1-d}(3\delta+2\alpha)\le5\rho\delta.
\]
For \(k>12d\), Case 1 therefore gives \(W_k(g)/\rho\le5\delta\). In Case 2 the squared triangle inequality for the tail projection gives \(W_k(g)/\rho\le10\delta+8/\sqrt{k}\). For \(k\le12d\), the trivial \(W_k(g)/\rho\le1\) suffices for the boxed bound.

This rules out divergent normalized tail witnesses in the proposed regime \(\delta\le d/\sqrt{k}\). The remaining obstruction is explicit: the decoder pays for bad fibers by their **entire** squared mass, not by their high-degree tail. When \(\delta\sqrt{k}/d\) is unbounded, that error does not exclude a witness, and the argument gives no reduction of general \(P\) to the near-two regime.
