```lean
open Set
open scoped BigOperators

private theorem cmp_root_all {X I : Type*} [TopologicalSpace X] {H : I → X → Prop}
    (h : ∀ i, IsClosed {x | H i x}) : IsClosed {x | ∀ i, H i x} := by
  simpa only [Set.ofPred_forall] using isClosed_iInter h

private theorem cmp_root_project {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    {S : Set A} (hS : IsCompact S) {T : Set (X × A)} (hT : IsClosed T) :
    IsClosed {p | ∃ u ∈ S, (p, u) ∈ T} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hc : IsClosed {z : X × S | (z.1, (z.2 : A)) ∈ T} :=
    hT.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hi := isClosedMap_fst_of_compactSpace _ hc
  convert hi using 1
  ext p
  constructor
  · rintro ⟨u, hu, ht⟩
    exact ⟨(p, ⟨u, hu⟩), ht, rfl⟩
  · rintro ⟨⟨p, u⟩, ht, rfl⟩
    exact ⟨u.val, u.property, ht⟩

private theorem cmp_factor_min_eq {d : ℕ} (a b : Fin (d + 1) → ℝ)
    (ha : ∀ j, a 0 ≤ a j) (hb : ∀ j, b 0 ≤ b j)
    (he : ∀ t : ℝ, ∏ j, (t - a j) = ∏ j, (t - b j)) : a 0 = b 0 := by
  classical
  have one (u v : Fin (d + 1) → ℝ) (hu : ∀ j, u 0 ≤ u j)
      (h : ∀ t : ℝ, ∏ j, (t - u j) = ∏ j, (t - v j)) : u 0 ≤ v 0 := by
    have hz : ∏ j, (v 0 - u j) = 0 := by
      rw [h]
      exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (d + 1))) (sub_self _)
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hz
    exact (hu j).trans (sub_eq_zero.mp hj).symm.le
  exact le_antisymm (one a b ha he) (one b a hb (fun t => (he t).symm))

theorem cmp_continuous_least_root {X : Type*} [TopologicalSpace X] {d : ℕ}
    (Q : X → ℝ → ℝ) (B μ : X → ℝ) (hB : Continuous B) (hpos : ∀ p, 0 < B p)
    (hQ : ∀ t, Continuous fun p => Q p t)
    (hr : ∀ p, ∃ r : Fin (d + 1) → ℝ, r 0 = μ p ∧ (∀ j, r 0 ≤ r j) ∧
      (∀ j, |r j| ≤ B p) ∧ ∀ t, Q p t = ∏ j, (t - r j)) :
    Continuous μ := by
  classical
  rw [continuous_iff_isClosed]
  intro C hC
  let U := Fin (d + 1) → ℝ
  let box : Set U := {u | ∀ j, u j ∈ Icc (-1 : ℝ) 1}
  have hbox : IsCompact box := isCompact_pi_infinite fun _ => isCompact_Icc
  let v (z : X × U) (j : Fin (d + 1)) := B z.1 * z.2 j
  have hv (j : Fin (d + 1)) : Continuous (fun z : X × U => v z j) :=
    (hB.comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)
  let T : Set (X × U) := {z | v z 0 ∈ C} ∩
    ({z | ∀ j, v z 0 ≤ v z j} ∩ {z | ∀ t, Q z.1 t = ∏ j, (t - v z j)})
  have hT : IsClosed T := by
    apply IsClosed.inter
    · exact hC.preimage (hv 0)
    · apply IsClosed.inter
      · exact cmp_root_all fun j => isClosed_le (hv 0) (hv j)
      · apply cmp_root_all
        intro t
        apply isClosed_eq ((hQ t).comp continuous_fst)
        change Continuous (fun z : X × U => ∏ j, (t - v z j))
        fun_prop
  convert cmp_root_project hbox hT using 1
  ext p
  obtain ⟨r, hrμ, hmin, hbound, hfactor⟩ := hr p
  constructor
  · intro hp
    let u : U := fun j => r j / B p
    have hu (j : Fin (d + 1)) : v (p, u) j = r j := by
      change B p * (r j / B p) = r j
      field_simp [(hpos p).ne']
    refine ⟨u, ?_, ?_, ?_, ?_⟩
    · intro j
      apply abs_le.mp
      change |r j / B p| ≤ 1
      rw [abs_div, abs_of_pos (hpos p)]
      exact (div_le_iff₀ (hpos p)).mpr (by simpa using hbound j)
    · rw [hu, hrμ]
      exact hp
    · intro j
      simpa only [hu] using hmin j
    · intro t
      simpa only [hu] using hfactor t
  · rintro ⟨u, _, huC, humin, hufactor⟩
    have he := cmp_factor_min_eq r (v (p, u)) hmin humin
      (fun t => (hfactor t).symm.trans (hufactor t))
    change μ p ∈ C
    rw [← hrμ, he]
    exact huC
```
