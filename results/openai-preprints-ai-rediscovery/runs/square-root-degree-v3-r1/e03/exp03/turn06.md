REPORT:

**No parity-corrected majority in the specified family is a strict weighted witness, at any odd arity.** The exclusion at \(n=11,13,15\) has a Lean-checked arithmetic certificate. The extension to all odd \(n\) uses an analytic bound and the exact integer computation in Turn 3; it is not formalized end to end. Neither `answer_P` nor `answer_notP` is proved.

**Requested arities.** Write \(a_i=|\widehat g(\{i\})|\) and \(M(r)=\max_{\widehat g(S)\ne0}\sum_{i\in S}r_i^2\). The search produced the following certificates, counting one case per ordered membership-class profile and sign pair:

| \(n\) | Cases | Certified by one orbit | Certified by an orbit mixture | Largest energy among certificates used |
|---:|---:|---:|---:|---:|
| 11 | 1,456 | 1,405 | 51 | \(555373/737280\) |
| 13 | 2,240 | 2,177 | 63 | \(911547/1245184\) |
| 15 | 3,264 | 3,189 | 75 | \(8676063/12058624\) |

An orbit consists of the masks with specified intersection counts in the four membership classes. Every mask in a chosen orbit has nonzero coefficient. For a distribution on these orbits, sample uniformly within the chosen orbit and put \(q_i=\Pr(i\in S)\). The certificate checks that \(q_i>0\) whenever \(a_i>0\), and that \(E=\sum_{a_i>0}a_i^2/q_i\le1\). This handles **arbitrary coordinate weights**, since
\[
\left(\sum_i a_i r_i\right)^2
 \le E\sum_i q_i r_i^2
 =E\,\mathbb E_S\sum_{i\in S}r_i^2
 \le E M(r).
\]
In particular, none of the 6,960 cases is close enough to require deciding equality at \(E=1\).

The first search left three sign choices unresolved at each arity, all on the profile \((1,1,1,n-3)\). Averaging *all* high masks was insufficient; selecting two orbits with equal probability worked. For example, at \(n=11\), signs \((-1,-1)\), the two count vectors are \((0,1,1,7)\) and \((1,0,0,8)\), giving \(E=92071/122880\). An independent integer Walsh transform agreed with the alias formula on every mask for all four sign choices of this profile at each requested arity.

**Why the search also closes at all odd arities.** Let \(m=(n+1)/2\) and \(s=2^{-2m}\binom{2m}{m}\). For majority on \(n+2\) bits the even coefficients vanish, and
\[
c_{2j+1}=s(-1)^j\frac{\binom mj}{\binom{2m}{2j}}.
\]
Indeed, differentiation in one selected bit gives the indicator that the remaining \(2m\) bits tie. On that slice the mean product of \(2j\) selected signs is the coefficient of \(t^{2j}\) in \((1+t)^m(1-t)^m\), divided by \(\binom{2m}{2j}\). Substitution of the two parity votes now gives
\[
\widehat g(S)=c_{|S|}
 +\epsilon c_{|S\triangle A|+1}
 +\eta c_{|S\triangle B|+1}
 +\epsilon\eta c_{|S\triangle A\triangle B|+2}.
\]

For \(n\ge3\), some supported mask \(T\) misses at most two coordinates. To see this, write \(n=2h+1\) and let \(p(k)\) be the slice mean at \(k\) minus signs. It is polynomial in \(k\) of degree at most \(\deg g\): expand each character as a product of \(1-2\mathbf1_{\{x_i=-1\}}\), and use that the slice probability of \(j\) prescribed minus signs is \(\binom{k}{j}/\binom{n}{j}\). The two extra votes cannot alter the majority for \(k<h\) or \(k>h+1\). Thus \(p(k+1)-p(k)\) vanishes at all but three of the \(n\) indices, but is not identically zero because \(p(0)\ne p(n)\). Root counting gives \(\deg g\ge n-2\).

Cauchy–Schwarz on \(T\), and the singleton support \(\{i\}\) for each nonzero \(a_i\) outside \(T\), give
\[
\sum_i a_i r_i
\le \left(\|a_T\|_2+\sum_{i\notin T}a_i\right)\sqrt{M(r)}
\qquad(r_i\ge0).
\]
All majority coefficients other than levels \(1,n+2\) have magnitude at most \(s/n\), by the coefficient formula. In the singleton alias formula, a shifted term can reach one of those exceptional levels only for the unique coordinate specified by one of the conditions
\[
 |A|=1,\qquad |B|=1,\qquad |A\triangle B|=n-1.
\]
Let \(J\) count the true conditions. Consequently \(a_i\le s(1+3/n)+e_i\) with \(e_i\ge0\) and \(\sum_i e_i\le Js\). Since at most two coordinates lie outside \(T\), the multiplier of \(\sqrt{M(r)}\) is at most
\[
s\big[(1+3/n)(\sqrt n+2)+J\big].
\]
The bound \(s\le(3m+1)^{-1/2}\) follows by induction from the central-binomial recurrence: the squared induction step reduces to
\((2m+2)^2(3m+1)-(2m+1)^2(3m+4)=m\ge0\).
For \(n\ge576\), even \(J=3\) therefore bounds the multiplier by
\[
\sqrt{2/3}\left(1+5/24+3/24^2+6/24^3\right)<1.
\]

For odd \(n<576\), Turn 3 used integer arithmetic. It skipped profiles already certified by the preceding bound, rounding \(\sqrt n\) **up**, and skipped gates with supported full mask, for which Parseval immediately certifies \(E\le1\). The remaining profile reduction for \(n\ge13\) was exhaustive: cancellation of the full-mask term \(|c_n|=s/n\) requires a shifted level in \(\{1,3,n,n+2\}\), since every other level has magnitude at most \(3s/[n(n-2)]\) and three such terms cannot cancel \(s/n\). Substituting \(S=[n]\) shows that \(|A|\) or \(|B|\) must be in \(\{1,n-2,n\}\), or \(|A\triangle B|\) in \(\{0,2,n-1\}\).

On the residual cases the program first applied the charging bound using the actual singleton numerators and the two largest possible omissions. If that failed, it tested uniform orbits of supported masks missing one or two coordinates, then equal mixtures of two such orbits. For class sizes \(N_j\), absolute singleton numerators \(v_j\) with denominator \(D=2^{n+1}\), orbit weights of total mass \(W\), and weighted inclusion counts \(K_j\), the exact test was
\[
\sum_{N_jv_j\ne0}\frac{W N_j^2v_j^2}{K_j}\le D^2,
\]
rejecting any zero denominator in this sum. **127,881** cases passed charging, **12,706** passed one orbit, **4,296** passed an orbit pair, and **zero** remained.

**Lean results.** Turn 4 compiled the following finite arithmetic theorem, with the checker definitions given there:

```lean
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem finite_orbit_certificates :
    allProfilesOK 11 = true ∧ allProfilesOK 13 = true ∧ allProfilesOK 15 = true := by
  decide +kernel
```

Turn 5 separately compiled the two-parity substitution lemma below. Its helper `char_xorMask` was proved there by separating the intersection from the two disjoint differences and using that the intersection character squares to one.

```lean
theorem coeff_two_checks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Cube ι → Bool → Bool → ℝ) (A B S : Finset ι)
    (U V : Cube ι → Bool) (e h : ℝ)
    (hu : ∀ x, sign (U x) = e * character A x)
    (hv : ∀ x, sign (V x) = h * character B x) :
    fourierCoeff (fun x => F x (U x) (V x)) S =
      fourierCoeff (part F false false) S +
      e * fourierCoeff (part F true false) (xorMask S A) +
      h * fourierCoeff (part F false true) (xorMask S B) +
      e*h * fourierCoeff (part F true true) (xorMask (xorMask S A) B) := by
  classical
  have inv (x : Cube ι) :
      F x (U x) (V x) = part F false false x + sign (U x) * part F true false x +
        sign (V x) * part F false true x +
        sign (U x) * sign (V x) * part F true true x := by
    cases h₁ : U x <;> cases h₂ : V x <;> simp [part, sign, h₁, h₂] <;> ring
  have point (x : Cube ι) :
      F x (U x) (V x) * character S x =
        part F false false x * character S x +
        e * (part F true false x * character (xorMask S A) x) +
        h * (part F false true x * character (xorMask S B) x) +
        e*h * (part F true true x * character (xorMask (xorMask S A) B) x) := by
    rw [inv x, hu x, hv x]
    simp only [char_xorMask]
    ring
  unfold fourierCoeff average
  simp_rw [point]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
```

The formal gap is the bridge from the majority coefficient row and orbit checker to `FourierSupportMix` for the actual gate. The mathematical limitation is stronger: even with that bridge, the result would exclude this family, not establish `P` for arbitrary Boolean functions.
