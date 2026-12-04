```lean
namespace QuarticContact

noncomputable section

open Set

private theorem zero_in_right_closure : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
  have hm : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  first
  | simpa only [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] using hm
  | simpa only [closure_Ioo (by norm_num : (0 : ℝ) < 1)] using hm

theorem contact_section {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (g f q : Z → ℝ) (k : ℝ → ℝ)
    (hg : Continuous g) (hf : Continuous f) (hq : Continuous q) (hk : Continuous k)
    (hn : ∀ z, 0 ≤ g z)
    (hub : ∀ s : ℝ, 0 < s → ∀ z, s * (f z + s*q z - k s) ≤ g z)
    (hit : ∀ s : ℝ, 0 < s → ∃ z, g z = s * (f z + s*q z - k s)) :
    (∀ z, g z = 0 → f z ≤ k 0) ∧ ∃ z, g z = 0 ∧ f z = k 0 := by
  have upper (z : Z) (hz : g z = 0) : f z ≤ k 0 := by
    let T : Set ℝ := {s | f z + s*q z ≤ k s}
    have hc : IsClosed T := isClosed_le (by fun_prop) hk
    have hi : Ioo (0 : ℝ) 1 ⊆ T := by
      intro s hs
      change f z + s*q z ≤ k s
      have h := hub s hs.1 z
      rw [hz] at h
      by_contra! h'
      exact (mul_pos hs.1 (sub_pos.mpr h')).not_ge h
    have hp : (0 : ℝ) ∈ T := closure_minimal hi hc zero_in_right_closure
    simpa [T] using hp
  let T : Set (ℝ × Z) :=
    {p | g p.2 = p.1 * (f p.2 + p.1*q p.2 - k p.1)} ∩
    {p | k p.1 ≤ f p.2 + p.1*q p.2}
  have hT : IsClosed T := by
    apply IsClosed.inter
    · apply isClosed_eq <;> fun_prop
    · apply isClosed_le <;> fun_prop
  let K : Set (ℝ × Z) := (Icc (0 : ℝ) 1 ×ˢ (univ : Set Z)) ∩ T
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_univ).inter_right hT
  have hc : IsClosed (Prod.fst '' K) := (hK.image continuous_fst).isClosed
  have hi : Ioo (0 : ℝ) 1 ⊆ Prod.fst '' K := by
    intro s hs
    obtain ⟨z, hz⟩ := hit s hs.1
    have hh := hn z
    rw [hz] at hh
    have hp := nonneg_of_mul_nonneg_right hh hs.1
    exact ⟨(s,z), ⟨⟨⟨hs.1.le, hs.2.le⟩, mem_univ z⟩, hz, sub_nonneg.mp hp⟩, rfl⟩
  obtain ⟨⟨s,z⟩, hs, he⟩ := closure_minimal hi hc zero_in_right_closure
  change s = 0 at he
  subst s
  have hg0 : g z = 0 := by simpa using hs.2.1
  have hl : k 0 ≤ f z := by simpa using hs.2.2
  exact ⟨upper, z, hg0, le_antisymm (upper z hg0) hl⟩

def slope (u v w s : ℝ) : ℝ :=
  Real.sqrt (2*(u^2+v^2+w^2) +
    s*(2*(u^2*v+u*v^2+v^2*w+v*w^2+w^2*u+w*u^2)-4*u*v*w) +
    s^2*(u^2*v^2+v^2*w^2+w^2*u^2))

theorem sqrt_sign_ray (u v w s : ℝ) (hs : 0 ≤ s) :
    let x := 1+s*u
    let y := 1+s*v
    let z := 1+s*w
    Real.sqrt (x^2*y^2 + y^2*z^2 + z^2*x^2 + 1 - 4*x*y*z) = s * slope u v w s := by
  dsimp only
  unfold slope
  rw [← Real.sqrt_sq hs, ← Real.sqrt_mul (sq_nonneg s)]
  congr 1 <;> ring_nf <;> simp [Real.sq_sqrt (sq_nonneg s), Real.sqrt_sq hs] <;> ring

theorem sign_contact_sphere {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (g X Y W : Z → ℝ) (Q : ℝ → ℝ → ℝ → Z → ℝ)
    (hg : Continuous g) (hX : Continuous X) (hY : Continuous Y) (hW : Continuous W)
    (hQ : ∀ u v w, Continuous (Q u v w)) (hn : ∀ z, 0 ≤ g z)
    (hub : ∀ u v w s : ℝ, 0 < s → ∀ z,
      s*(u*X z + v*Y z + w*W z + s*Q u v w z - slope u v w s) ≤ g z)
    (hit : ∀ u v w s : ℝ, 0 < s → ∃ z,
      g z = s*(u*X z + v*Y z + w*W z + s*Q u v w z - slope u v w s)) :
    (∀ z, g z = 0 → (X z)^2 + (Y z)^2 + (W z)^2 ≤ 2) ∧
    ∀ a b c : ℝ, a^2+b^2+c^2 = 2 →
      ∃ z, g z = 0 ∧ X z = a ∧ Y z = b ∧ W z = c := by
  have supp (u v w : ℝ) :
      (∀ z, g z = 0 → u*X z + v*Y z + w*W z ≤ Real.sqrt (2*(u^2+v^2+w^2))) ∧
      ∃ z, g z = 0 ∧ u*X z + v*Y z + w*W z = Real.sqrt (2*(u^2+v^2+w^2)) := by
    have h := contact_section g (fun z => u*X z + v*Y z + w*W z) (Q u v w) (slope u v w)
      hg (by fun_prop) (hQ u v w) (by unfold slope; fun_prop) hn (hub u v w) (hit u v w)
    simpa [slope] using h
  have ball (z : Z) (hz : g z = 0) : (X z)^2+(Y z)^2+(W z)^2 ≤ 2 := by
    let n := (X z)^2+(Y z)^2+(W z)^2
    change n ≤ 2
    have hn' : 0 ≤ n := by dsimp [n]; positivity
    have h : n ≤ Real.sqrt (2*n) := by
      simpa only [n, pow_two] using (supp (X z) (Y z) (W z)).1 z hz
    have h2 := mul_le_mul h h hn' (Real.sqrt_nonneg _)
    have he := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn')
    by_contra! ht
    nlinarith only [h2, he, mul_pos (show 0 < n by linarith only [ht]) (sub_pos.mpr ht)]
  refine ⟨ball, ?_⟩
  intro a b c habc
  obtain ⟨z, hz, he⟩ := (supp a b c).2
  have he' : a*X z + b*Y z + c*W z = 2 := by rw [he, habc]; norm_num
  have hb := ball z hz
  have hd : (X z-a)^2 + (Y z-b)^2 + (W z-c)^2 = 0 := by
    apply le_antisymm
    · nlinarith only [he', hb, habc]
    · positivity
  have kill (r s t : ℝ) (h : r^2+s^2+t^2 = 0) : r = 0 := by
    by_contra hr
    have hp : 0 < r^2 := by positivity
    nlinarith only [hp, sq_nonneg s, sq_nonneg t, h]
  exact ⟨z, hz, sub_eq_zero.mp (kill _ _ _ hd),
    sub_eq_zero.mp (kill (Y z-b) (W z-c) (X z-a) (by linarith only [hd])),
    sub_eq_zero.mp (kill (W z-c) (X z-a) (Y z-b) (by linarith only [hd]))⟩

theorem contact_not_in_plane {Z : Type*} (g X Y W : Z → ℝ)
    (hit : ∀ a b c : ℝ, a^2+b^2+c^2 = 2 →
      ∃ z, g z = 0 ∧ X z = a ∧ Y z = b ∧ W z = c)
    (d e f k : ℝ) (flat : ∀ z, g z = 0 → d*X z + e*Y z + f*W z = k) :
    d = 0 ∧ e = 0 ∧ f = 0 ∧ k = 0 := by
  have h (a b c : ℝ) (hs : a^2+b^2+c^2 = 2) : d*a+e*b+f*c = k := by
    obtain ⟨z,hz,rfl,rfl,rfl⟩ := hit a b c hs
    exact flat z hz
  have h₁ := h 1 1 0 (by norm_num)
  have h₂ := h 1 (-1) 0 (by norm_num)
  have h₃ := h (-1) 1 0 (by norm_num)
  have h₄ := h 1 0 1 (by norm_num)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end
end QuarticContact
```
