REPORT:

Neither `answer_P` nor `answer_notP` was proved. **The cubic fixed-point amplification criterion is ruled out, even for cycles of arbitrary length.** In fact, the singleton bound holds with \(C=1\) for compositions on disjoint inputs that use the same gate at each position of a layer, with each gate of Fourier degree at most three. Lean proved the one-gate polynomial inequality below; its connection to Boolean gates and its composition consequences are mathematical arguments, not Lean theorems.

**Why the screen covers every cubic gate.** Let \(G(p)\) be the probability of a negative output under independent inputs of negative probability \(p\). This polynomial has degree at most the Fourier degree: the sign-mean response is \(Q(t)=\sum_S\widehat f(S)t^{|S|}\), and \(G(p)=(1-Q(1-2p))/2\). Write \(e=G(0)\), \(h=G(1)\), and let \(s,r\) be the endpoint sensitivities. The derivatives are \(A=G'(0)=(1-2e)s\) and \(B=G'(1)=(2h-1)r\), by summing the single-coordinate changes at each endpoint. Thus the unique degree-at-most-three response is
\[
G(p)=e+Ap+[3(h-e)-2A-B]p^2+[A+B-2(h-e)]p^3.
\]

A degree-at-most-three gate has at most 12 relevant coordinates. Indeed, each relevant coordinate's half-difference is a nonzero multilinear polynomial of degree at most two. Fixing the variables outside a maximum-degree monomial leaves that monomial's coefficient unchanged, so the half-difference is nonzero on at least \(1/4\) of inputs. Its mean square equals that coordinate's influence since its values are \(0,\pm1\). The sum of influences is \(\sum_S |S|\widehat f(S)^2\le3\) by Parseval. We may therefore pad the gate to 12 inputs.

If \(G(p)=\sum_j c_jp^j\) on \(n\) inputs, the number of negative outputs on the weight-\(k\) layer is exactly
\[
z_k=\sum_{j\le k}c_j\binom{n-j}{k-j}.
\]
This follows by expanding \(p^j=p^j(p+(1-p))^{n-j}\) and comparing coefficients in the basis \(p^k(1-p)^{n-k}\). So \(0\le z_k\le\binom nk\) is necessary. Seven sensitive coordinates at either endpoint would give, by restricting to those seven and reflecting inputs and output as needed, a seven-input gate with \(e=0,s=7\). The first Lean lemma below excludes every possible opposite endpoint for that restriction. Hence \(s,r\le6\).

Of the initial 676 profiles, **126** survived these necessary conditions: 2 constant, 2 linear, 10 quadratic, and 112 cubic responses. Exact fixed-point isolation found no single-map hit and no hit among 2,044 two-map symmetry representatives at squared-multiplier threshold 9. Checking the smaller thresholds given by the products of the actual bias-polynomial degrees also found no hit. No Boolean realizability test was needed: even the superset of realizable profiles had no survivor of the amplification test.

**The stronger certificate.** Put \(V(p)=p(1-p)\) and \(d=\deg G\). For every surviving profile Lean proved
\[
G'(p)^4 V(p)^3\ \le\ d^2 V(G(p))^3 \qquad(0\le p<1).
\]
The finite certificate covers each quarter interval by writing \(p=(j+(j+1)t)/(4(1+t))\), \(t\ge0\). After clearing the positive denominator, the difference between the right and left sides has nonnegative integer coefficients. The coefficient check used `decide +kernel`.

For a cycle \(p_{i+1}=G_i(p_i)\) with \(p_m=p_0\in(0,1)\), constant stages give multiplier zero. Otherwise all \(p_i\) are interior: under an interior bias every input has positive probability and a nonconstant Boolean gate attains both outputs. Multiplying the certified inequalities cancels every \(V(p_i)^3\), giving
\[
\bigl|(G_{m-1}\circ\cdots\circ G_0)'(p_0)\bigr|^2
   \le \prod_i \deg G_i .
\]
This is also the multiplier in sign-mean coordinates, since \(Q'(t)=G'((1-t)/2)\). Thus no such cycle meets the proposed strict amplification criterion.

For the stated \(C=1\) consequence, start instead at \(p_0=1/2\), without assuming a cycle. The uncancelled factor is \(V(p_m)^3/V(1/2)^3\le1\). Independence of disjoint inputs makes the composed gate's bias polynomial \(H=G_{m-1}\circ\cdots\circ G_0\). If it is nonconstant, \(\deg H=\prod_i\deg G_i\), and \(\deg H\) is at most the composed gate's Fourier degree. Finally \(H'(1/2)=Q_f'(0)=\sum_i\widehat f(\{i\})\). This proves the claimed subclass bound, including the constant-response case where the derivative is zero. It does not cover arbitrary Boolean functions.

The public lemmas compiled in turn 5 with the following Lean text, using that turn's `CubicBias` definitions and private certificate helpers:

```lean
theorem cubic_seven_sensitive_excluded :
    ∀ (h : Fin 2) (r : Fin 8), (cubicProfile 0 h 7 r).layers 7 = false := by
  decide +kernel

theorem cubic_bias_weight_bound (e h : Fin 2) (s r : Fin 7)
    (hk : (cubicProfile e h s r).layers 12 = true) (p : ℝ) (hp : 0 ≤ p) (hp' : p < 1) :
    (cubicProfile e h s r).slope p ^ 4 * (p*(1-p))^3 ≤
      ((cubicProfile e h s r).deg : ℝ)^2 *
        ((cubicProfile e h s r).value p * (1-(cubicProfile e h s r).value p))^3 := by
  obtain ⟨j, hj, hj'⟩ : ∃ j : Fin 4, (j.val : ℝ) ≤ 4*p ∧ 4*p < (j.val : ℝ)+1 := by
    by_cases h₁ : 4*p < 1
    · exact ⟨0, by norm_num <;> linarith, by norm_num <;> linarith⟩
    by_cases h₂ : 4*p < 2
    · exact ⟨1, by norm_num <;> linarith, by norm_num <;> linarith⟩
    by_cases h₃ : 4*p < 3
    · exact ⟨2, by norm_num <;> linarith, by norm_num <;> linarith⟩
    exact ⟨3, by norm_num <;> linarith, by norm_num <;> linarith⟩
  let I : ℝ := j.val
  let t := (4*p-I)/(I+1-4*p)
  have hden : 0 < I+1-4*p := sub_pos.mpr hj'
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hj) hden.le
  have hsub : I+(I+1)*t = p*(4*(1+t)) := by
    dsimp only [t]
    field_simp [ne_of_gt hden] <;> ring
  have hn := ccEvalNN t ht _ (ccFinite e h s r hk j)
  have hE0 : ccEval t [4,4] = 4*(1+t) := by simp [ccEval] <;> ring
  have hN0 : ccEval t [(j.val : ℤ), (j.val : ℤ)+1] = I+(I+1)*t := by
    simp [ccEval, I] <;> ring
  rw [ccCert, ccEvalDisc, hE0, hN0, hsub, ccFactor] at hn
  have he : 0 < 4*(1+t) := by linarith
  exact le_of_not_gt (fun hbad =>
    (not_lt_of_ge hn) (mul_neg_of_pos_of_neg (pow_pos he 18) (sub_neg.mpr hbad)))
```
