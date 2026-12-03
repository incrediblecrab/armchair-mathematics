REPORT:

Neither `answer_P` nor `answer_notP` is proved. For the ternary operator \(W\), I obtained an **asymptotically sharp bound on the least perturbation needed for one horizon doubling**. The perturbation preserves every old zero exactly. I also found a later moment where this repair creates a larger normalized defect, so the bound does not yet iterate.

Write \(L_D\) for the residue cylinders at \(D=3^L\), use normalized indicators \(e_i=\sqrt D\,1_{i+D\mathbb Z_3}\), and put \(b_n=\prod_{j=0}^{n-1}w(j)\), with \(b_0=1\). For \(x=\sum h_i e_i\) and \(0\le n<D\), the cylinder quadratic form is
\[
 B(x,W^n x)=\sum_{i=0}^{D-1-n}
       \frac{b_{i+n}}{b_i}\,h_i h_{D-1-n-i}.
\]
Indeed, these are exactly the starting residues whose shift does not wrap. A wrapping term contains one tail weight, whose Haar mean is zero.

**Exact finite repair.** Let \(x\) be any unit cylinder vector and choose a cut \(D=3^L>2N+1\) containing it. Define
\[
 r_n=B(x,W^n x),\qquad
 E=\left(\sum_{\substack{0\le n\le N\\n\ {\rm even}}}|r_n/b_n|^2\right)^{1/2}.
\]
There is a unit vector \(x'\in L_{9D}\) with all moments through \(N\) zero and
\[
 \|x'-x\|^2=2-2/\sqrt{1+E}\le E .
\]

Here is the construction for \(E>0\); otherwise take \(x'=x\). On the tail after the cut, with first two digits \(t_0,t_1\), use
\[
 v(t)=\sqrt3\,1_{\{t_0=1\}}g(t_1),\qquad g=(1,-2,1)/\sqrt2 .
\]
This is a real, centered unit vector fixed by reflection \(t\mapsto-1-t\), so \(B(v,v)=1\) on the tail. Also \(B(1,W_Lv)=0\): the tail weight is constant on \(t_0=1\), where \(v\) has mean zero. Skewness gives \(B(v,W_L1)=B(v,W_Lv)=0\).

Put \(u=\sqrt{E/2}\) and
\[
 h=u e_0-\sum_{\substack{0\le n\le N\\n\ {\rm even}}}
            \frac{r_n}{2u b_n}e_{D-1-n},\qquad y=h\otimes v .
\]
For \(n\le N\), a mixed term between \(x\) and \(y\) has tail pairing either between \(1\) and \(v\), or, on a wrap, between one of them and \(W_L\) applied to the other. All vanish. For \(B(y,W^ny)\), wraps vanish too. Two indices from the high end of \(h\) cannot sum to \(D-1-n\), since \(D>2N+1\). Thus for even \(n\) the only contributing pair is \(0,D-1-n\) in its two orders. Both weights are \(b_n\), by the reflection identity and even parity. This gives \(B(y,W^ny)=-r_n\). Odd moments vanish by skewness. Finally \(y\perp x\) and \(\|y\|^2=E\), giving the claimed distance for \(x'=(x+y)/\sqrt{1+E}\).

**Sharp doubling example.** Take \(d=3^m\), \(m\ge1\), and start with \(x=e_{d-1}\in L_d\). A moment can be nonzero only if \(n\equiv1\pmod d\), by the reflected supports. Thus all moments through \(d-1\) vanish, and the only defect through \(2d-2\) is at \(n=d+1\). With \(\beta=b_{d-1}\), one has
\[
 W^{d+1}x=\beta e_0\otimes W_m^2 1,\qquad
 b_{d+1}=\beta a_m a_0,\qquad
 \int W_m^2 1=-a_m^2/3 .
\]
For the last identity, the output on tail digit \(2\) has weight product \(-a_m^2\); the other two digits each involve a deeper tail weight of mean zero. Consequently the repair cost parameter is
\[
 E=\varepsilon_d=\frac{a_m}{3a_0}=\frac23\,2^{-d}.
\]

Conversely, let \(t=\|z-x\|\) for **any** vector \(z\) solving the doubled horizon, without a cylinder restriction. We have \(\|W^n\|=|b_n|\): among \(n\) consecutive arguments at least \(\lfloor n/3^j\rfloor\) have \(j\) trailing twos for each \(j\), and starting at zero attains all these minima. Also \(\|W^{d+1}x\|/|b_{d+1}|\le a_m/a_0=3\varepsilon_d\). Expanding the vanishing quadratic form of \(z=x+(z-x)\) at this even power, the two mixed terms are equal. Hence
\[
 \varepsilon_d\le 6\varepsilon_d t+t^2.
\]
Together with the construction, this places the infimum distance to a unit doubled-horizon solution between \(\sqrt{\varepsilon_d+9\varepsilon_d^2}-3\varepsilon_d\) and \(\sqrt{\varepsilon_d}\). In particular it is asymptotic to \(\sqrt{2/3}\,2^{-d/2}\).

**Why this does not iterate yet.** For the explicit repair above with \(D=9d\), the later normalized moment is
\[
 \frac{B(x',W^{6D}x')}{b_{6D}}
   =\frac{\sqrt{\varepsilon_d}}{9\sqrt3(1+\varepsilon_d)} .
\]
To see this, the normalized power at \(6D\) is the identity on the prefix times the tail power \(W_L^6\) divided by its starting weight product. This normalized tail power is itself the identity on the first tail digit times the normalized \(W_{L+1}^2\) on the rest. Applied to \(1\), the latter has digit means \((0,0,1)\). Its pairing with the tag \(v\), including the first digit, is therefore \(1/(3\sqrt6)\). On the prefix the two self-pairings vanish by reflected supports. The mixed prefix pairing is \(u/3\): only index \(0\) of \(h\) meets the reflection of \(x\), whose coefficient there is \(1/3\). Adding the two mixed terms and dividing by \(1+\varepsilon_d\) gives the formula.

Thus the first doubling is inexpensive even at the optimal scale, but a later defect of this particular repair is of order \(\sqrt{\varepsilon_d}\), not \(O(\varepsilon_d)\). Varying \(d\) in the sharp bound varies the **starting vector**; it does not give summable changes along one trajectory. The finite repair is viable, but I did not obtain a nonzero norm limit satisfying every moment equation, or a Lean proof of either requested theorem.
