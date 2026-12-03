REPORT:

Neither `answer_P` nor `answer_notP` is proved. I obtained an obstruction to the proposed relaxation: **for every fixed \(m\), imposing all odd-integer cuts supported on at most \(m\) cube points still permits singleton objective \(\Omega_m(d^2)\)**. This includes arbitrary integer coefficients, not just coefficients in \(\{-1,1\}\). The obstruction is a family of kernels, not Boolean functions. Cuts whose support grows with \(d\) remain a viable line of attack.

### Exact results at small degree

Write \(J(H)=\sum_{i,j}\widehat H(\{i\},\{j\})\), so that \(J(H)=(\operatorname{singletonSum}f)^2\) for the permutation-averaged kernel of \(f\).

For **\(n=7,d=3\)**, the exact optimum after adding triangle cuts is **\(9/4\)**. Just two triangle orbits suffice. Here is a compact form of the rational dual from Turn 8. Average also over simultaneous input negation, which preserves \(J\), the constraints, and the degree cutoff. Identify a cube point with its set of negative coordinates. Put \(x=\{1,2\}\), \(o=\varnothing\), and
\[
R_y=H(x,y)-H(x,o)+H(y,o).
\]
Write \(H(a,b)=\langle V(a),V(b)\rangle\), \(v_S=\widehat V(S)\), and \(Q=\sum_{|S|=2}v_S\). The identity is
\[
J=\frac78R_{\{1\}}+\frac{35}{16}R_{\{3\}}
-\frac{13}{16}H(o,o)
-\frac94\left\|v_\varnothing+\frac29Q\right\|^2
-\frac{11}{36}\|Q\|^2.
\]
To check the identity, index the common Gram entry \(\langle v_S,v_T\rangle\) by \((k,l,r)=(\min(|S|,|T|),\max(|S|,|T|),|S\cap T|)\). The coefficient in \(H(a,b)\) is the sum of \((-1)^{|S\cap a|+|T\cap b|}\) over the ordered pairs in that orbit. In \(14R_{\{1\}}+35R_{\{3\}}-13H(o,o)-16J\), the only nonzero coefficients are
\[
(0,0,0):36,\quad (0,2,0):336,\quad
(2,2,0):1400,\quad (2,2,1):1400,\quad (2,2,2):140.
\]
These give precisely the two squared norms above. Both \(R_y\le1\) are triangle cuts and \(H(o,o)=1\), giving \(J\le9/4\). Embedded three-bit majority attains equality.

There is a **strict gap before adding triangles**, independent of solver tolerances. Take \(v_x=(x,0)/\sqrt n\), a unit \(u\) with projection \(\lambda v_{\mathbf1}\) onto the first \(n\) coordinates, and \(s=\langle u,v_x\rangle\). The unit cubic lift \(V(x)=-2s u+(4s^2-1)v_x\) has
\[
\mathbb E\!\left[V(X)\sum_i X_i\right]
=-2\lambda u+\left(4\lambda^2(3n-2)/n^2-1\right)v_{\mathbf1}.
\]
This follows by expanding the second and fourth Rademacher moments. At \(n=7,\lambda^2=49/76\), its squared norm is \(49/19>9/4\).

For **arbitrary \(n\) and degree at most three**, Turn 5 obtained the rational upper bound
\[
J\le \frac{307521}{109373}<3.
\]
That certificate uses incidence-Gram PSD rows and four averaged edge-plus-point cuts. The latter are valid because the edge difference \(D=f(x^{i,+})-f(x^{i,-})\) satisfies \(D^2\ge\pm2D f(z)\). The LP selected the rows; the final dual identity and nonnegativity of its multipliers were checked over the rationals, not in Lean. In contrast, the projected-layer cut pools of Turn 14 returned numerical upper bounds \(4.2120,8.8112,11.5367\) at degrees \(4,5,6\). These are relaxation bounds, not witnesses.

### Why bounded-support odd cuts cannot settle the question

Fix \(m\). Let \(d\ge 2^{m+1}\) be odd. I use two permutation-invariant, unit-diagonal PSD kernels, each of degree at most \(d\) in either argument.

* **Lift \(G\).** With \(v_x\) as above, take \(u=\tfrac12v_{\mathbf1}+\tfrac{\sqrt3}{2}e_{n+1}\), \(s_x=\langle u,v_x\rangle\), and
  \[
  V(x)=T_d(s_x)u+U_{d-1}(s_x)(v_x-s_xu),\qquad G(x,y)=\langle V(x),V(y)\rangle .
  \]
  The Chebyshev identity \(T_d(s)^2+(1-s^2)U_{d-1}(s)^2=1\) gives the unit diagonal.
* **Collision kernel \(K\).** Sample \(d\) coordinates independently with replacement. Let \(K(x,y)\) be the probability that the observed words agree. For each sample the kernel is the Gram matrix of the observed-word indicator vectors. Each indicator depends on at most \(d\) coordinates.

I claim that some finite \(L_m\), independent of \(n,d\), makes \(H=(G+L_m K)/(1+L_m)\) pass every odd cut on at most \(m\) points.

1. Let the cut coefficients be \(b_j\) on points \(x_j\). For a coordinate sample, let \(p_w\) be their total signed mass at observed word \(w\). Then \(b^\top Kb=\mathbb E\sum_w p_w^2\ge|\sum_j b_j|\), by integrality. Thus absolute mass at least three is handled by \(G\succeq0\) and \(L_m\ge1\). For the remaining cuts, negate \(b\) if necessary to make its mass one.
2. Choose a base point \(y\) coordinatewise: the side disagreeing with \(y_i\) must have signed mass at most zero. This is possible because the two integer masses sum to one. Group coordinates by the subset of rows disagreeing with \(y_i\); there are at most \(h=2^m\) types. Write \(r_a\) for the fraction of coordinates of type \(a\). For nonempty sets \(S\) of types, let \(\mu_S\) be the signed mass of rows disagreeing on every type in \(S\). If the sample hits every type in \(S\), this intersection is an observed-word event contained in one of the chosen nonpositive-mass sides. The integer estimate `HashCutBarrier.minority_charge` from Turn 17 therefore gives
   \[
   2|\mu_S|\Pr(\text{hit every type in }S)\le b^\top Kb-1.
   \]
   Here the samplewise excess \(\sum_w p_w^2-1\) is nonnegative even on samples that miss \(S\).
3. Flip any set \(U\) of types from \(y\), producing \(x(U)\). Expand
   \[
   \langle V(y),V(x(U))\rangle=1+\sum_{\varnothing\ne S\subseteq U}\delta_S
   \]
   by ordinary finite differences. There is a constant \(D_m\) such that
   \[
   |\delta_S|\le D_m\Pr(\text{hit every type in }S).
   \]
   To see this, interpolate each flip by \(z_a\in[0,1]\). The scalar product is
   \[
   T_d(s_y)T_d(s(z))+
   U_{d-1}(s_y)U_{d-1}(s(z))\bigl(t(z)-s_y s(z)\bigr),
   \]
   where \(s,t\) are affine, \(|s|\le1/2\), \(|t|\le1\), \(|\partial_a s|\le r_a\), and \(|\partial_a t|\le2r_a\). On this interval the order-\(k\) derivatives of \(T_d,U_{d-1}\) are at most \(C_k d^k\): differentiate \(\cos(d\arccos s)\) and \(\sin(d\arccos s)/\sqrt{1-s^2}\), whose nonoscillating factors have bounded derivatives there. Integrate the differences for types with \(dr_a\le1\), and use the two endpoint terms for each remaining difference. This gives
   \[
   |\delta_S|\le C_m'\prod_{a\in S}\min(1,dr_a).
   \]
   Conversely, allocate \(\lfloor d/|S|\rfloor\) independent draws to each type in \(S\). The probability of hitting each in its allocated draws is at least
   \((4|S|)^{-|S|}\prod_{a\in S}\min(1,dr_a)\), using \(1-(1-r)^k\ge\tfrac12\min(1,kr)\). This proves the claimed comparison.
4. Put \(W=\sum_j b_jV(x_j)\). Projection onto the unit vector \(V(y)\) yields
   \[
   b^\top Gb=\|W\|^2\ge2\langle V(y),W\rangle-1
   =1+2\sum_{S\ne\varnothing}\mu_S\delta_S.
   \]
   Steps 2–3 bound the absolute contribution of each summand, including its factor two, by \(D_m(b^\top Kb-1)\). There are at most \(2^h-1\) summands. Taking \(L_m=\max(1,(2^h-1)D_m)\) proves \(b^\top Hb\ge1\).
5. Finally, \(J(G)=\|\mathbb E[V(X)\sum_iX_i]\|^2\). Its vector's projection onto \(u\) tends, for fixed odd \(d\) and \(n\to\infty\), to \(T_d'(0)/2=\pm d/2\). Indeed, write \(t=n^{-1}\sum_iX_i\) and expand \(T_d(t/2)\). The linear term contributes \(T_d'(0)/2\) since \(n\mathbb Et^2=1\); every higher odd term contributes \(O_d(n\mathbb Et^4)=O_d(1/n)\). As \(J(K)\ge0\),
   \[
   \liminf_{n\to\infty}J(H)\ge\frac{d^2}{4(1+L_m)}.
   \]

Thus adding **all** triangles, pentagons, or even arbitrary integer cuts of any one fixed support bound cannot give \(J=O(d)\). The derivative and hit-probability argument above is informal; the integer charge and the final repair implication were checked in Lean.

### Unrestricted cuts and Lean artifacts

The complete compiling Lean texts are **Turn 9** (`OddCutLattice.moment_surjective`, `moment_exchange`, `all_odd_iff`), **Turn 11** (`TriangleBarrier.collision_margin`, `collision_scale`, `signed_triangle_slack`, `collision_repair`), **Turn 17** (`HashCutBarrier.minority_charge`, `hash_repair`), and **Turn 19** (`WalshOddAnchor.anchor`, `charge`, `parity_repair`). The key integer lemma used in step 2 has the following compiled statement:

```lean
theorem minority_charge {α : Type*} [Fintype α] (p : α → ℤ)
    (mass : ∑ i, p i = 1) (A B : Finset α) (sub : A ⊆ B)
    (minor : ∑ i ∈ B, p i ≤ 0) :
    2 * |∑ i ∈ A, p i| ≤ (∑ i, p i ^ 2) - 1
```

Turn 9 identifies an important difference when the support bound is removed: after the integral upper-subset transform, the Newton cut coefficients are **arbitrary integers**, subject only to oddness of the empty coefficient. Turn 19 gives a complementary Walsh-coordinate fact: for every odd cut there is a *single* signed point \(e,y\) with \(\sum_x b_x\chi_S(x)\equiv e\chi_S(y)\pmod4\) simultaneously for every \(S\). Turn 13 used large-support integer cuts to separate the very lift/collision mixture above: at \(d=45,\ n=10^{30}\), an exact rational cut forces the lift weight below \(0.002083\).

The bounded-support line therefore has a definite negative result **about the relaxation**. The unrestricted cuts detect defects that no fixed support size can control uniformly. I found neither a uniform upper bound from those cuts nor a Boolean function violating \(P\).
