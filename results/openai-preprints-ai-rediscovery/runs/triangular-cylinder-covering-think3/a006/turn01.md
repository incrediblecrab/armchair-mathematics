```lean
/-- In the tetrahedron `|x| ≤ 1-t`, `|y| ≤ t`, the height weight
`1 / max t (1-t)` charges either horizontal edge direction uniformly at its
longest fibers. For a transverse direction `(p,q,1)`, this gives its exact
largest weighted chord, including attainment. The chord endpoints suffice
for feasibility since the tetrahedron is convex. -/
theorem oppositeEdge_sharp_weighted_repair_chord (p q : ℝ) :
    let U := max 1 |p|
    let V := max 1 |q|
    let load := fun a b : ℝ => ∫ s : ℝ in 0..1,
      (b-a) / max (a+s*(b-a)) (1-(a+s*(b-a)))
    IsGreatest {w : ℝ | ∃ a b x y : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      |x| ≤ 1-a ∧ |x+p*(b-a)| ≤ 1-b ∧
      |y| ≤ a ∧ |y+q*(b-a)| ≤ b ∧ w = load a b}
      (load ((V-1)/(U+V)) ((V+1)/(U+V))) := by
  intro U V load
  have hU : 1 ≤ U := le_max_left _ _
  have hV : 1 ≤ V := le_max_left _ _
  have hp : |p| ≤ U := le_max_right _ _
  have hq : |q| ≤ V := le_max_right _ _
  have hS : 0 < U+V := by linarith
  let a := (V-1)/(U+V)
  let b := (V+1)/(U+V)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hV) hS.le
  have hb : b ≤ 1 := (div_le_one hS).mpr (by linarith)
  have hd : 0 < b-a := by
    dsimp only [a,b]
    rw [← sub_div]
    exact div_pos (by linarith) hS
  have eU : U*(b-a) = 2-a-b := by
    dsimp only [a,b]
    field_simp [hS.ne'] <;> ring
  have eV : V*(b-a) = a+b := by
    dsimp only [a,b]
    field_simp [hS.ne'] <;> ring
  constructor
  · have fit (d A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (h : |d| ≤ A+B) :
        ∃ x : ℝ, |x| ≤ A ∧ |x+d| ≤ B := by
      obtain ⟨hl,hr⟩ := abs_le.mp h
      let x := max (-A) (-B-d)
      have h₁ : -A ≤ x := le_max_left _ _
      have h₂ : -B-d ≤ x := le_max_right _ _
      have h₃ : x ≤ A := max_le (by linarith) (by linarith)
      have h₄ : x ≤ B-d := max_le (by linarith) (by linarith)
      exact ⟨x, abs_le.mpr ⟨h₁,h₃⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have px : |p*(b-a)| ≤ (1-a)+(1-b) := by
      rw [abs_mul, abs_of_nonneg hd.le]
      linarith only [mul_le_mul_of_nonneg_right hp hd.le, eU]
    have qy : |q*(b-a)| ≤ a+b := by
      rw [abs_mul, abs_of_nonneg hd.le, ← eV]
      exact mul_le_mul_of_nonneg_right hq hd.le
    obtain ⟨x,hx,hx'⟩ := fit _ _ _ (by linarith) (by linarith) px
    obtain ⟨y,hy,hy'⟩ := fit _ _ _ ha (by linarith) qy
    exact ⟨a,b,x,y,ha,(sub_pos.mp hd).le,hb,hx,hx',hy,hy',rfl⟩
  · rintro w ⟨u,v,x,y,hu,huv,hv,hx,hx',hy,hy',rfl⟩
    have move (k z : ℝ) : |k|*(v-u) ≤ |z+k*(v-u)|+|z| := by
      have h := abs_add_le (z+k*(v-u)) (-z)
      rw [show z+k*(v-u)+ -z = k*(v-u) by ring, abs_neg, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr huv)] at h
      exact h
    have pu : U*(v-u) ≤ 2-u-v := by
      change max 1 |p| * (v-u) ≤ _
      rcases le_total |p| 1 with h | h
      · rw [max_eq_left h, one_mul]
        linarith
      · rw [max_eq_right h]
        linarith only [move p x, hx, hx']
    have qv : V*(v-u) ≤ u+v := by
      change max 1 |q| * (v-u) ≤ _
      rcases le_total |q| 1 with h | h
      · rw [max_eq_left h, one_mul]
        linarith
      · rw [max_eq_right h]
        linarith only [move q y, hy, hy']
    have hl : (v-u)*a ≤ (b-a)*u := by
      have e : (V*(b-a))*(v-u) = (a+b)*(v-u) := by rw [eV]
      nlinarith only [mul_le_mul_of_nonneg_right qv hd.le, e]
    have hr : (v-u)*(1-a) ≤ (b-a)*(1-u) := by
      have e : (U*(b-a))*(v-u) = (2-a-b)*(v-u) := by rw [eU]
      nlinarith only [mul_le_mul_of_nonneg_right pu hd.le, e]
    have pos (t : ℝ) : 0 < max t (1-t) := by
      linarith only [le_max_left t (1-t), le_max_right t (1-t)]
    have cont (i j : ℝ) : Continuous (fun s : ℝ =>
        (j-i) / max (i+s*(j-i)) (1-(i+s*(j-i)))) := by
      apply Continuous.div
      · exact continuous_const
      · fun_prop
      · intro s
        exact (pos _).ne'
    apply intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
      ((cont u v).intervalIntegrable _ _) ((cont a b).intervalIntegrable _ _)
    intro s _
    apply (div_le_div_iff₀ (pos _) (pos _)).mpr
    rcases le_total (1-(a+s*(b-a))) (a+s*(b-a)) with h | h
    · rw [max_eq_left h]
      calc
        _ ≤ (b-a)*(u+s*(v-u)) := by nlinarith only [hl]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hd.le
    · rw [max_eq_right h]
      calc
        _ ≤ (b-a)*(1-(u+s*(v-u))) := by nlinarith only [hr]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hd.le
```
