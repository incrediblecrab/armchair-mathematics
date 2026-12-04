```lean
namespace ExpensiveRows

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

-- The first operator includes the bit in the mask; the second omits it.
-- Neither operator is assumed invertible, or even nonzero.
abbrev Layers (V : Type*) [AddCommGroup V] [Module ℚ V] (n : ℕ) :=
  Fin n → (V →ₗ[ℚ] V) × (V →ₗ[ℚ] V)

def row (v : V) : (n : ℕ) → Layers V n → Cube (Fin n) → V
  | 0, _, _ => v
  | n+1, L, s =>
      (if s 0 then (L 0).1 else (L 0).2)
        (row v n (fun i => L i.succ) (fun i => s i.succ))

def omissions {n : ℕ} (s : Cube (Fin n)) : ℕ :=
  ∑ i, if s i then 0 else 1

def reach (v : V) : (n : ℕ) → Layers V n → Submodule ℚ V
  | 0, _ => Submodule.span ℚ {v}
  | n+1, L =>
      let S := reach v n (fun i => L i.succ)
      S.map (L 0).1 ⊔ S.map (L 0).2

-- Charge the include operator only for rank it actually loses on
-- previously reachable rows, rather than for its full ambient nullity.
def loss (v : V) : (n : ℕ) → Layers V n → ℕ
  | 0, _ => 0
  | n+1, L =>
      let S := reach v n (fun i => L i.succ)
      loss v n (fun i => L i.succ) +
        (Module.finrank ℚ S - Module.finrank ℚ (S.map (L 0).1))

theorem row_mem (v : V) (n : ℕ) (L : Layers V n) (s : Cube (Fin n)) :
    row v n L s ∈ reach v n L := by
  induction n with
  | zero => exact Submodule.subset_span (by simp)
  | succ n ih =>
    let S := reach v n (fun i => L i.succ)
    let y := row v n (fun i => L i.succ) (fun i => s i.succ)
    have hy : y ∈ S := ih _ _
    change (if s 0 then (L 0).1 else (L 0).2) y ∈ S.map (L 0).1 ⊔ S.map (L 0).2
    cases h : s 0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (le_sup_right : S.map (L 0).2 ≤ S.map (L 0).1 ⊔ S.map (L 0).2)
        ⟨y, hy, rfl⟩
    | true =>
      simp only [↓reduceIte]
      exact (le_sup_left : S.map (L 0).1 ≤ S.map (L 0).1 ⊔ S.map (L 0).2)
        ⟨y, hy, rfl⟩

private theorem omissions_cons {n : ℕ} (s : Cube (Fin n)) (b : Bool) :
    omissions (Fin.cons b s) = (if b then 0 else 1) + omissions s := by
  simp [omissions, Fin.sum_univ_succ]

-- If ANY row escapes W, so does a mask omitting at most
-- dim(reach) - dim(initial span) + cumulative include-rank loss bits.
theorem escape (v : V) (n : ℕ) (L : Layers V n) (W : Submodule ℚ V)
    (live : ¬ reach v n L ≤ W) :
    ∃ s : Cube (Fin n), row v n L s ∉ W ∧
      omissions s + Module.finrank ℚ (Submodule.span ℚ {v}) ≤
        Module.finrank ℚ (reach v n L) + loss v n L := by
  induction n generalizing W with
  | zero =>
    have hv : v ∉ W := by
      intro h
      apply live
      apply Submodule.span_le.mpr
      simpa using h
    exact ⟨fun _ => false, hv, by simp [omissions, reach, loss]⟩
  | succ n ih =>
    let P : Layers V n := fun i => L i.succ
    let S := reach v n P
    let B := S.map (L 0).1
    let A := S.map (L 0).2
    change ¬ B ⊔ A ≤ W at live
    have old := loss v n P
    by_cases hb : B ≤ W
    · have ha : ¬ A ≤ W := fun ha => live (sup_le hb ha)
      have pull : ¬ S ≤ W.comap (L 0).2 :=
        fun h => ha (Submodule.map_le_iff_le_comap.mpr h)
      obtain ⟨s,hs,hc⟩ := ih P (W.comap (L 0).2) pull
      have strict : B < B ⊔ A :=
        lt_of_le_not_ge le_sup_left (fun h => live (h.trans hb))
      have dim : Module.finrank ℚ B < Module.finrank ℚ (B ⊔ A) := by
        first | exact Submodule.finrank_lt_finrank_of_lt strict | exact? 
      refine ⟨Fin.cons false s, ?_, ?_⟩
      · change (L 0).2 (row v n P s) ∉ W
        exact hs
      · rw [omissions_cons]
        change 1 + omissions s + Module.finrank ℚ (Submodule.span ℚ {v}) ≤
          Module.finrank ℚ (B ⊔ A) +
            (loss v n P + (Module.finrank ℚ S - Module.finrank ℚ B))
        change omissions s + Module.finrank ℚ (Submodule.span ℚ {v}) ≤
          Module.finrank ℚ S + loss v n P at hc
        omega
    · have pull : ¬ S ≤ W.comap (L 0).1 :=
        fun h => hb (Submodule.map_le_iff_le_comap.mpr h)
      obtain ⟨s,hs,hc⟩ := ih P (W.comap (L 0).1) pull
      have dim : Module.finrank ℚ B ≤ Module.finrank ℚ (B ⊔ A) :=
        Submodule.finrank_mono le_sup_left
      refine ⟨Fin.cons true s, ?_, ?_⟩
      · change (L 0).1 (row v n P s) ∉ W
        exact hs
      · rw [omissions_cons]
        change 0 + omissions s + Module.finrank ℚ (Submodule.span ℚ {v}) ≤
          Module.finrank ℚ (B ⊔ A) +
            (loss v n P + (Module.finrank ℚ S - Module.finrank ℚ B))
        change omissions s + Module.finrank ℚ (Submodule.span ℚ {v}) ≤
          Module.finrank ℚ S + loss v n P at hc
        omega

theorem flag_complete (v : V) (n : ℕ) (L : Layers V n) :
    Submodule.span ℚ
      {x | ∃ s : Cube (Fin n), x = row v n L s ∧
        omissions s + Module.finrank ℚ (Submodule.span ℚ {v}) ≤
          Module.finrank ℚ (reach v n L) + loss v n L} = reach v n L := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨s,rfl,_⟩
    exact row_mem v n L s
  · by_contra hn
    obtain ⟨s, hs, hc⟩ := escape v n L _ hn
    exact hs (Submodule.subset_span ⟨s,rfl,hc⟩)

end
end ExpensiveRows
```
