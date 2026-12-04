REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The tags match self-moments exactly, even with carries, and the wrapped mixed-moment norm is \(O((2/3)^{s/2})\). But this does not give small repairs:** with a common unit tail and one vector held fixed, the norm required to cancel the mixed moments can tend to **one** as the block length grows.

**Digit calculation.** Write \(r_a=(1,a,1)/\sqrt3\) for \(a=\pm1\), so \(t=r_1\) and \(v=r_{-1}\). Let \(U(z)(x_0,x_1,x_2)=(zx_2,x_0,-x_1)\). With \(d=(2+ab)/3\) and \(f=(a-b)/3\), direct multiplication gives the four moments \(r_a^*U(z)^k r_b\), for \(k=0,1,2,3\):
\[
d,\qquad f+z/3,\qquad -1/3+fz,\qquad -dz.
\]
At \(z=0\) the self arrays are both \((1,0,-1/3)\); the mixed arrays are \((1/3,\pm2/3,-1/3)\), each of squared norm \(2/3\). The two self arrays agree as *polynomials* in \(z\), including at exponent three. This last exponent matters when a lower digit sends a carry into exponent two.

**Carry-replacement bound.** Put \(\varepsilon_j=2^{-2\cdot3^j}\). On digit \(j\), the actual operator is \(X_j=U(\varepsilon_j X_{j+1})\) and the carry-free operator is \(N_j=U(0)\), amplified on the other digits. Both are contractions and \(\|X_j-N_j\|\le\varepsilon_j\), since their only difference is the wrap entry. For a word \(k\in\{0,1,2\}^s\), let \(D_k=\prod_{j=L}^{L+s-1}X_j^{k_j}\), and define \(D_k^0\) using \(N_j\). Telescoping the individual contraction factors gives \(\|D_k-D_k^0\|\le\sum_j k_j\varepsilon_j\). Summing squares over the \(3^s\) words proves the proposed bound
\[
\left(\sum_k\|D_k-D_k^0\|^2\right)^{1/2}
 \le 2\,3^{s/2}\sum_{j=L}^{L+s-1}2^{-2\cdot3^j}.
\]

**Suppression survives wrapping even at fixed \(L\).** After contracting a prefix between the tags, record its two real coefficient arrays \(x,y\), for the identity and incoming carry respectively. Initially they are \(1,0\). If \(M_k(z)\) denotes the digit moment above, appending digit \(k\) gives \(xM_k(z)+yM_{k+1}(z)\) with \(z=\varepsilon_j X_{j+1}\). This proves exact wrapped self-matching for every block length, since \(M_k\) is identical for \(tt\) and \(vv\).

For the norm calculation put \(p=\|x\|_2^2,\ q=\|y\|_2^2,\ B=f^2+1/9,\ A=d^2+B\). Collecting the constant and carry coefficients for \(k=0,1,2\) and taking dot products gives
\[
p'=Ap+Bq,\qquad q'=\varepsilon_j^2(Bp+Aq),\qquad
\langle x',y'\rangle=\tfrac59\varepsilon_j\langle x,y\rangle .
\]
Thus the two channels remain orthogonal. For mixed tags \(A=2/3,\ B=5/9\). Since \(B+A\varepsilon_j^2\le A+B\varepsilon_j^2\), iteration gives
\[
 (2/3)^s\le p\le p+q
 \le (2/3)^s\prod_{j=L}^{L+s-1}(1+\tfrac56\varepsilon_j^2).
\]
The product is bounded independently of \(L,s\) by \(\exp(\tfrac56\sum_{j\ge0}\varepsilon_j^2)\). This controls the actual tail, not just a scalar substitute: writing \(S=X_{L+s}\) on the tail, for any unit \(h\) the sum of \(\|(x_kI+y_kS)h\|^2\) is exactly \(p+q\|Sh\|^2\), by channel orthogonality.

**Obstruction to repair.** Take \(s\ge1,\ D=3^s\), and use the same unit tail in \(T_h=t^{\otimes s}\otimes h\) and \(V_h=v^{\otimes s}\otimes h\). Index words by their base-three integer \(n<D\). Acting on head coordinate \(i\), \(D_n\) lands at \(i+n\bmod D\), with one terminal carry precisely if \(i+n\ge D\). Consequently coordinate \(r\) of \(\sqrt D\,D_nT_h\) is \(A_{rn}h+B_{rn}Sh\), where:

- The no-terminal-carry matrix \(A\) is lower triangular, \(|A_{rn}|\le1\), and \(|A_{nn}|=1\): the diagonal starts at input coordinate zero and encounters no carry at any digit.
- Every entry of \(B\) has modulus at most \(\varepsilon_{L+s-1}\), because a terminal carry uses the last wrap entry.

Let \(\sigma_r\in\{\pm1\}\) be the head signs of \(\sqrt D\,V_h\). Solve \(Ac=\sigma\) by forward substitution. Then \(|c_r|\le1+\sum_{n<r}|c_n|\le2^r\), so
\[
\left\|\sum_n c_n D_nT_h-V_h\right\|
 \le \varepsilon_{L+s-1}(2^D-1)<2^{-D}\qquad(L\ge1).
\]
The error bound follows coordinatewise from \(Bc/\sqrt D\); the last inequality uses \(2\cdot3^{L+s-1}\ge2D\). Hence for \(\mathcal E=\operatorname{span}\{D_nT_h:n<D\}\), orthogonal projection gives
\[
\operatorname{dist}(V_h,\mathcal E^\perp)
=\|P_{\mathcal E}V_h\|>\sqrt{1-4^{-D}}.
\]
So an exponentially small array of mixed moments coexists with a nearly unit cost to make those very moments zero.

For the *full* polynomial orbit there is even exact containment \(V_h\in K_W(T_h)\). Indeed set \(F(z)=\det(A+zB)\), so \(F(0)\ne0\), and \(g(z)=\operatorname{adj}(A+zB)\sigma\). The coordinate formula gives
\[
\sum_n g_n(\widehat S)D_nT_h=F(\widehat S)V_h,
\]
where \(\widehat S\) is \(S\) amplified over the head. Both \(\widehat S=X_{L+s}\) and each \(D_n\) are scalar multiples of powers of \(W\). Moreover \(R=I-F(\widehat S)/F(0)\) is \(\widehat S\) times a commuting polynomial in \(\widehat S\), so \(\lim_m\|R^m\|^{1/m}=0\) by quasinilpotence. The Neumann series therefore puts \(F(\widehat S)^{-1}\) in the norm closure of the polynomials in \(W\), proving the containment. This rules out the fixed-vector, common-tail repair; it does not rule out coordinated changes to both vectors on a nested trajectory. No summable repair estimate for such a trajectory was established.

**Lean status.** No whole-file run compiled cleanly. Both runs hit the supplied `strip_polynomial_factors` case-label error (`h` versus `ind`); the carry-replacement submission additionally failed in its contraction-product helper. The two Gram lemmas below had no declaration-local errors in turn 6:

```lean
open scoped BigOperators

theorem tag_digit_gram (a b e x y : ℝ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    let d := (2 + a*b)/3
    let f := (a-b)/3
    let B := f^2 + 1/9
    let A := d^2 + B
    let u := d*x + f*y
    let v := f*x - y/3
    let w := -x/3
    let U := e*y/3
    let V := e*(x/3 + f*y)
    let W := e*(f*x - d*y)
    u^2 + v^2 + w^2 = A*x^2 + B*y^2 ∧
    U^2 + V^2 + W^2 = e^2*(B*x^2 + A*y^2) ∧
    u*U + v*V + w*W = (5/9)*e*x*y := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    dsimp only <;> refine ⟨?_, ?_, ?_⟩ <;> ring

theorem tag_word_gram_bounds (a b e p q : ℕ → ℝ)
    (h₀ : p 0 = 1 ∧ q 0 = 0) (hq : ∀ j, 0 ≤ q j)
    (hb : ∀ j, 0 ≤ b j) (hba : ∀ j, b j ≤ a j) (he : ∀ j, e j ^ 2 ≤ 1)
    (hs : ∀ j, p (j+1) = a j*p j + b j*q j ∧
      q (j+1) = e j^2*(b j*p j + a j*q j)) (s : ℕ) :
    (∏ j ∈ Finset.range s, a j) ≤ p s ∧
    p s + q s ≤ ∏ j ∈ Finset.range s, (a j + b j*e j^2) := by
  induction s with
  | zero => simp [h₀.1, h₀.2]
  | succ n ih =>
    have ha := (hb n).trans (hba n)
    have hd : b n + a n*e n^2 ≤ a n + b n*e n^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hba n)) (sub_nonneg.mpr (he n))]
    constructor
    · rw [Finset.prod_range_succ, (hs n).1]
      exact (mul_le_mul_of_nonneg_right ih.1 ha).trans
        (by nlinarith [mul_nonneg (hb n) (hq n)])
    · rw [Finset.prod_range_succ]
      calc
        p (n+1) + q (n+1) =
            p n*(a n + b n*e n^2) + q n*(b n + a n*e n^2) := by
              rw [(hs n).1, (hs n).2]; ring
        _ ≤ p n*(a n + b n*e n^2) + q n*(a n + b n*e n^2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (hq n))
        _ = (p n + q n)*(a n + b n*e n^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ih.2
          (add_nonneg ha (mul_nonneg (hb n) (sq_nonneg _)))
```
