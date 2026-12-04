```lean
namespace BipyramidOverlap

def triangle (d : Fin 3 → ℝ) : Set (ℝ × ℝ) :=
  {p | d 0 ≤ p.1 ∧ d 1 ≤ p.2 ∧ d 2 ≤ 1 - p.1 - p.2}

def chartBody (a b : Fin 3 → ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {z | z.1 ∈ triangle (fun i => max (z.2*a i) (z.2*b i))}

def bary (p : ℝ × ℝ) : Fin 3 → ℝ := ![p.1, p.2, 1-p.1-p.2]

theorem mem_chartBody_iff (a b : Fin 3 → ℝ) (p : ℝ × ℝ) (t : ℝ) :
    (p,t) ∈ chartBody a b ↔ ∀ i, t*a i ≤ bary p i ∧ t*b i ≤ bary p i := by
  constructor
  · rintro ⟨h₀,h₁,h₂⟩ i
    fin_cases i
    · exact max_le_iff.mp h₀
    · exact max_le_iff.mp h₁
    · exact max_le_iff.mp h₂
  · intro H
    exact ⟨max_le (H 0).1 (H 0).2, max_le (H 1).1 (H 1).2,
      max_le (H 2).1 (H 2).2⟩

theorem chartBody_isClosed (a b : Fin 3 → ℝ) : IsClosed (chartBody a b) := by
  change IsClosed ({z : (ℝ × ℝ) × ℝ | max (z.2*a 0) (z.2*b 0) ≤ z.1.1} ∩
    ({z | max (z.2*a 1) (z.2*b 1) ≤ z.1.2} ∩
     {z | max (z.2*a 2) (z.2*b 2) ≤ 1-z.1.1-z.1.2}))
  apply IsClosed.inter
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · apply IsClosed.inter <;> exact isClosed_le (by fun_prop) (by fun_prop)

theorem chartBody_height_bounds (a b : Fin 3 → ℝ) (h k : ℝ)
    (hh : 0 < h) (hk : 0 < k)
    (ha : ∑ i, a i = 1/h) (hb : ∑ i, b i = -1/k)
    {p : ℝ × ℝ} {t : ℝ} (ht : (p,t) ∈ chartBody a b) : t ∈ Icc (-k) h := by
  have H := (mem_chartBody_iff a b p t).mp ht
  have bound (d : Fin 3 → ℝ) (hd : ∀ i, t*d i ≤ bary p i) :
      t*(∑ i, d i) ≤ 1 := by
    calc
      _ = ∑ i, t*d i := Finset.mul_sum _ _ _
      _ ≤ ∑ i, bary p i := Finset.sum_le_sum (fun i _ => hd i)
      _ = 1 := by simp [Fin.sum_univ_three, bary] <;> ring
  have A := bound a fun i => (H i).1
  have B := bound b fun i => (H i).2
  rw [ha] at A
  rw [hb] at B
  have hA : t/h ≤ 1 := by convert A using 1 <;> ring
  have hB : (-t)/k ≤ 1 := by convert B using 1 <;> ring
  exact ⟨by linarith only [(div_le_iff₀ hk).mp hB],
    by linarith only [(div_le_iff₀ hh).mp hA]⟩

private def intervalForm (S : Set ℝ) : Prop := ∃ l u : ℝ, S = Icc l u

private theorem cut_interval {S : Set ℝ} (hS : intervalForm S) (d v : ℝ) :
    intervalForm (S ∩ {t | t*d ≤ v}) := by
  obtain ⟨l,u,rfl⟩ := hS
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · refine ⟨max l ((-v)/(-d)), u, ?_⟩
    ext t
    change ((l ≤ t ∧ t ≤ u) ∧ t*d ≤ v) ↔ max l ((-v)/(-d)) ≤ t ∧ t ≤ u
    rw [max_le_iff, div_le_iff₀ (neg_pos.mpr hd), mul_neg, neg_le_neg_iff]
    tauto
  · by_cases hv : 0 ≤ v
    · exact ⟨l,u,by ext t; simp [hv]⟩
    · refine ⟨1,0,?_⟩
      ext t
      change ((l ≤ t ∧ t ≤ u) ∧ t*0 ≤ v) ↔ 1 ≤ t ∧ t ≤ 0
      constructor
      · rintro ⟨_,ht⟩
        exact (hv (by simpa using ht)).elim
      · rintro ⟨h₁,h₂⟩
        exfalso
        linarith
  · refine ⟨l, min u (v/d), ?_⟩
    ext t
    change ((l ≤ t ∧ t ≤ u) ∧ t*d ≤ v) ↔ l ≤ t ∧ t ≤ min u (v/d)
    rw [le_min_iff, le_div_iff₀ hd]
    tauto

-- Discharges the interval-fiber hypothesis of footprint_mass_le_shift,
-- including empty fibers and oblique projections outside the equator.
theorem chartBody_height_section (a b : Fin 3 → ℝ) (h k : ℝ)
    (hh : 0 < h) (hk : 0 < k)
    (ha : ∑ i, a i = 1/h) (hb : ∑ i, b i = -1/k) (p : ℝ × ℝ) :
    ∃ l u : ℝ, Prod.mk p ⁻¹' chartBody a b = Icc l u := by
  let cut (S : Set ℝ) (i : Fin 3) :=
    (S ∩ {t | t*a i ≤ bary p i}) ∩ {t | t*b i ≤ bary p i}
  have step (S : Set ℝ) (i : Fin 3) (hS : intervalForm S) : intervalForm (cut S i) :=
    cut_interval (cut_interval hS _ _) _ _
  have he : Prod.mk p ⁻¹' chartBody a b = cut (cut (cut (Icc (-k) h) 0) 1) 2 := by
    ext t
    constructor
    · intro ht
      have H := (mem_chartBody_iff a b p t).mp ht
      have ht' := chartBody_height_bounds a b h k hh hk ha hb (p := p) (t := t) ht
      exact ⟨⟨⟨⟨⟨⟨ht', (H 0).1⟩, (H 0).2⟩, (H 1).1⟩, (H 1).2⟩, (H 2).1⟩, (H 2).2⟩
    · rintro ⟨⟨⟨⟨⟨⟨_,A⟩,B⟩,C⟩,D⟩,E⟩,F⟩
      apply (mem_chartBody_iff a b p t).mpr
      intro i
      fin_cases i
      · exact ⟨A,B⟩
      · exact ⟨C,D⟩
      · exact ⟨E,F⟩
  rw [he]
  exact step _ 2 (step _ 1 (step _ 0 ⟨_,_,rfl⟩))

end BipyramidOverlap
```
