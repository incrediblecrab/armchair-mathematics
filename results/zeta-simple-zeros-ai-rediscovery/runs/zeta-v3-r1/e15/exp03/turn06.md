REPORT:

**The strongest Lean-verified density bound remains \(\kappa=0\).** With the definitions unchanged, the replacement theorem is:

```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)
```

The inequality holds at every height: \(-\varepsilon N(T)\le 0\le N_0^*(T)\). I did not establish a positive constant.

**Lean result for the Mellin weights.** Turn 5 elaborated every declaration through `MellinWeights.right_line_ratio`. The exact reusable source is the prefix of that block ending immediately before `theorem right_line_envelope`, followed by `end MellinWeights`. In particular, `reciprocal_series` proves summability and
\[
\sum_{n\ge0}\frac1{(n+a)^2+y^2}\le\frac{130}{1+|y|}\qquad(a\ge1/8).
\]
The telescoping estimate behind it is \(v(v+1)\le2(8u+|y|)^2\le130(u^2+y^2)\), where \(u=n+a\) and \(v=1+|y|+n\). Thus the \(n\)-th summand is at most \(130/v-130/(v+1)\).

This also gave a bound for the **actual gamma function**: at equal real parts at least \(1/8\), `gamma_vertical` proves \(|\Gamma(z)|\le e^{130|\Im z-\Im w|}|\Gamma(w)|\). The proof bounds the derivative of the finite logarithmic denominator of `Complex.GammaSeq` by \(130\), then passes the resulting inequality to the Gauss limit. The final accepted lemma combines this with gamma recurrence:

```lean
theorem right_line_ratio {z w : ℂ} (h : w.re = z.re) (hz : 1/8 ≤ z.re) :
    ‖Complex.Gamma (w + (2000 : ℂ)) / Complex.Gamma z‖ ≤
      (‖w‖ + 2000)^2000 * Real.exp (130 * |w.im-z.im|) := by
  have hp : 0 < z.re := by linarith
  have hw : 0 < w.re := by rwa [h]
  have hi := gamma_integer_shift w hw 2000 (‖w‖+2000) (by norm_num)
  have hv := gamma_vertical h (h ▸ hz)
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hp))]
  calc
    _ ≤ (‖w‖+2000)^2000 * ‖Complex.Gamma w‖ := by simpa using hi
    _ ≤ _ := (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (mul_assoc _ _ _).symm
```

The whole Turn 5 file did **not** compile: `right_line_envelope` hit maximum recursion depth at its final `ac_rfl`. After `rw [mul_pow]` the remaining identity is \(a((bc)d)=b(c(ad))\); it does not require expanding a power of degree \(4000\).

**Weight estimates on paper, not in Lean.** Fix \(R\), put \(L=\log T\), take \(T\le t\le2T\), and hold \(|\alpha|,|\beta|\le R/L\) fixed when differentiating in \(t\). For precision, the weight estimated here is
\[
 z_1=(1/2+\alpha+it)/2,\quad z_2=(1/2+\beta-it)/2,\qquad
 P(w,t)=\prod_{j=1}^2\frac{\Gamma(z_j+w/2)}{\Gamma(z_j)},\qquad
 V(x,t)=\frac1{2\pi i}\int_{(4000)}
       e^{w^2}(\pi x)^{-w}P(w,t)\,\frac{dw}{w}.
\]

On the right line \(w=4000+iv\), apply `right_line_ratio` with numerator base \(z_j+iv/2\). For all sufficiently large \(T\), its norm plus \(2000\) is at most \(T(2003+|v|)\). Multiplying the two bounds gives
\[
 e^{-v^2}|P(4000+iv,t)|
 \le T^{4000}(2003+|v|)^{4000}e^{130|v|-v^2}.
\]
The last factor including the polynomial is integrable, since \(130|v|-v^2\le-v^2/2\) for \(|v|\ge260\). Also \(|w|^{-1}\le1/4000\), so \(\lvert V(x,t)\rvert\ll_R(T/x)^{4000}\).

For the retained range move to \(w=-1/L+iv\). The only pole crossed is \(w=0\), with residue \(1\). Indeed, all numerator gamma arguments stay in the right half-plane; for fixed \(T,t,x\), Euler’s integral bounds their moduli by gamma at their real parts throughout the shift, and the Gaussian kills the horizontal integrals. Write \(s=w/2=-\delta+iv/2\). For \(z=a+iy\) equal to either \(z_j\), the beta integral gives
\[
 \left|\frac{\Gamma(z-\delta)}{\Gamma(z)}\right|
 =\frac{|B(z-\delta,\delta)|}{\Gamma(\delta)}
 \le\frac{\Gamma(a-\delta)}{\Gamma(a)}\ll 1.
\]
Here \(a-\delta,a\) stay in a compact subinterval of \([1/8,1]\). Applying `gamma_vertical` after this real shift gives \(|P(w,t)|\ll e^{130|v|}\), **including when \(v\) nearly cancels a gamma ordinate**.

For the derivatives, one can bound differences directly without a differentiated Stirling formula. Write \(\psi=\Gamma'/\Gamma\), \(A_n=n+z\), \(B_n=n+z+s\). The logarithmic derivatives of the Gauss product give
\[
 \psi(z+s)-\psi(z)=s\sum_{n\ge0}\frac1{A_nB_n},\qquad
 \psi'(z+s)-\psi'(z)=-s\sum_{n\ge0}
                 \frac{A_n^{-1}+B_n^{-1}}{A_nB_n}.
\]
To justify passage from finite products, on each compact subset of the right half-plane the logarithm of the ratio of successive Gauss approximants is
\(z\log(1+1/N)-\log(1+z/(N+1))=O(N^{-2})\). Thus convergence is locally uniform, and Cauchy’s formula gives convergence of derivatives. The limit is nonzero there.

By Cauchy–Schwarz and `reciprocal_series`,
\[
 \sum_n |A_nB_n|^{-1}\le
 \frac{130}{\sqrt{(1+|\Im z|)(1+|\Im(z+s)|)}}.
\]
If \(|v|\le T/2\), both ordinates have modulus at least \(T/8\) for large \(T\). The two displayed logarithmic derivative differences are therefore \(O(|s|/T)\) and \(O(|s|/T^2)\), respectively. For arbitrary \(v\) they are both \(O(|s|)\): the sum is at most \(130\), and each individual inverse is bounded by \(8\) using its real part.

In fact \(P_t=P D\) and \(P_{tt}=P(D^2+D_t)\), where \(D\) sums the first differences with factors \(z_j'=\pm i/2\), and \(D_t\) sums the second differences with factors \((z_j')^2\). In the outer range \(|v|>T/2\), absorb \(T^j\) using \(T<2|v|\). The two ranges together yield
\[
 T^j|\partial_t^jP(w,t)|\ll_R (1+|v|)^4 e^{130|v|}
 \qquad(0\le j\le2).
\]
After multiplication by the Gaussian this is an integrable majorant, so differentiation under the integral is justified. On this line \(|1/w|\le L\), and for \(1\le x\le T^{1.001}\) one has \(x^{1/L}\le e^{1.001}\). Including the residue gives the requested retained-range bound
\[
 T^j|\partial_t^j V(x,t)|\ll_R\log T\qquad(j=0,1,2).
\]

**Summed tail.** For bounded mollifier coefficients with the stated \((hkmn)^{-1/2}\) normalization, put \(H=T^{0.499}\), \(X=T^{1.001}\). Summing \((hk)^{-1/2}\) for \(h,k\le H\) costs \(O(H)\). Grouping \(mn=q\), the shifts cost at most \(q^{R/L}\). Integration over the dyadic \(t\)-interval therefore bounds the absolute tail by
\[
 \ll_R TH T^{4000}\sum_{q>X}d(q)q^{-4000-1/2+R/L}.
\]
On \(Y<q\le2Y\), the sum of \(d(q)\) is at most \(\sum_{m\le2Y}2Y/m\ll Y(1+\log(2Y))\). Summing the resulting geometric dyadic bound and using \(X^{R/L}=e^{1.001R}\) gives
\[
 \ll_R TH T^{4000}X^{1/2-4000}(1+\log X)
 \ll_R T^{-2.0005}\log T=o(T).
\]
This checks the cutoff **after** summing all four indices.

Thus the two-line approach gives the needed weight estimates on paper, and the uniform reciprocal series and individual right-line gamma ratio have Lean proofs. The Mellin integrals, their differentiated bounds, and the summed tail are not Lean-certified here. Even those estimates would control an error term, not identify the main zeta moment or prove its counting inequality for simple critical zeros.
