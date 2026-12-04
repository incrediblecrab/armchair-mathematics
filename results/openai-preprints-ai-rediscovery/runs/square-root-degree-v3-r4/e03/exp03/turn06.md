REPORT:

**The six-vertex graph search is excluded, even with one distinguished vertex.** More strongly, for every Boolean function on 15 bits of degree at most seven, without symmetry or antipodality assumptions, Lean checked
\[
L:=\operatorname{singletonSum}(f)\ \le\ \frac{12999}{4928}
<\frac{169}{64}<\sqrt7.
\]
Thus \(B=2^{15}L\) cannot meet the positive seed threshold. Padding with unused coordinates preserves both \(L\) and degree, so a degree-seven seed would require **at least 16 inputs**. This does not prove `answer_P` or `answer_notP`.

**Exact certificate.** Let \(w\) be the number of negative signs in \(x\). Set
\[
(c_1,c_9,c_{11},c_{13},c_{15})=(77,-3,6,4,-126)
\]
with other entries zero. Set \(q(0)=-42,\ q(2)=21,\ q(4)=2,\ q(5)=7\), extend by \(q(15-w)=-q(w)\), and set the remaining entries to zero. Then
\[
\sum_S c_{|S|}\chi_S(x)=128q(w).
\]
Indeed, choosing \(j\) positive and \(k\) negative coordinates makes the left side
\[
\sum_{j=0}^{15-w}\sum_{k=0}^{w}
\binom{15-w}{j}\binom wk(-1)^k c_{j+k}.
\]
`g15tab` checked the identity for all sixteen weights by `decide +kernel`. Multiplying by \(f\) and averaging kills levels \(9,11,13,15\), leaving exactly \(77L\). Since \(|f|=1\),
\[
77L\le\frac{128}{32768}\sum_{w=0}^{15}\binom{15}{w}|q(w)|
=\frac{128\cdot51996}{32768}.
\]
This gives the stated rational bound. The strict comparison uses \(4928=77\cdot64\), \(12999<77\cdot169\), and \(169^2<7\cdot64^2\).

**Boolean and graph refinements.** In fact \(L\le21/8\) for every such Boolean gate. Write its multilinear polynomial in the negative-bit indicators \(z_i=(1-x_i)/2\). Every nonconstant coefficient is even: by Möbius inversion it is an alternating sum of an even number of Boolean values. No monomial has degree above seven. Substituting back, each singleton coefficient is therefore an integer multiple of \(1/64\). Thus \(64L<169\) implies \(64L\le168\).

For an **antipodal distinguished-vertex gate**, the bound improves to \(L\le5/2\), or \(B\le81920\). Let \(H_j\) be the sum of gate values on shell \(j\). Then
\[
64L=-45H_0+17H_1-5H_2+H_3.
\]
To verify this identity, a character of size \(d\) contributes \(\sum_k(-1)^k\binom dk\binom{15-d}{j-k}\) to shell \(j\). Its contribution to the displayed combination is respectively \(64,0,0,0\) for \(d=1,3,5,7\), the only possible levels by antipodality and degree. All four shell sizes \(1,15,105,455\) are odd, so \(64L\) is even. Cycling the five undistinguished vertices partitions the edges into three orbits of size five. No edge set of size one, two, or three is fixed, so invariance makes \(H_1,H_2,H_3\) multiples of five. Hence \(10\mid64L\), and \(64L\le168\) improves to \(64L\le160\). This is an upper bound, not a claim of attainment.

**Lean status.** The checked prefix of turn 5 ends with the following declaration, using the helpers in that turn:

```lean
theorem fifteen_cube_septics_bound (f : Cube (Fin 15) → ℝ)
    (hf : IsBoolean f) (hd : fourierDegree f ≤ 7) :
    singletonSum f ≤ 12999 / 4928 := by
  have he : 77 * singletonSum f =
      (32768 : ℝ)⁻¹ * ∑ x, f x * (128 * (g15Q (g15Supp x).card : ℝ)) := by
    rw [← g15score f hd]
    simp_rw [g15raw, ← g15point, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro s _
    ring
  have bound (x : Cube (Fin 15)) :
      f x * (128 * (g15Q (g15Supp x).card : ℝ)) ≤
        128 * (|g15Q (g15Supp x).card| : ℤ) := by
    rw [Int.cast_abs]
    rcases hf x with h | h
    · rw [h]
      linarith [neg_abs_le (g15Q (g15Supp x).card : ℝ)]
    · rw [h]
      linarith [le_abs_self (g15Q (g15Supp x).card : ℝ)]
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun x _ => bound x)
  rw [← Finset.mul_sum, ← Int.cast_sum, g15abs] at hb
  exact g15arith he (by simpa only [Int.cast_ofNat] using hb)
```

The full submission did **not** compile: its sole error was recursion depth at line 481, the final application of `lt_of_le_of_lt` in the subsequent `fifteen_cube_septics_no_seed` wrapper. The rational-bound theorem above was accepted; the two integrality refinements are mathematical arguments, not claimed as Lean-checked theorems.
