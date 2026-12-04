```lean
namespace ExpensiveRows

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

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

def rk (S : Submodule ℚ V) : ℕ := Module.finrank ℚ S

def loss (v : V) : (n : ℕ) → Layers V n → ℕ
  | 0, _ => 0
  | n+1, L =>
      let S := reach v n (fun i => L i.succ)
      loss v n (fun i => L i.succ) + (rk S - rk (S.map (L 0).1))

theorem row_mem (v : V) (n : ℕ) (L : Layers V n) (s : Cube (Fin n)) :
    row v n L s ∈ reach v n L := by
  induction n with
  | zero =>
    change v ∈ Submodule.span ℚ {v}
    exact Submodule.subset_span (by simp)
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

theorem escape (v : V) (n : ℕ) (L : Layers V n) (W : Submodule ℚ V)
    (live : ¬ reach v n L ≤ W) :
    ∃ s : Cube (Fin n), row v n L s ∉ W ∧
      omissions s + rk (Submodule.span ℚ {v}) ≤ rk (reach v n L) + loss v n L := by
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
    by_cases hb : B ≤ W
    · have ha : ¬ A ≤ W := fun ha => live (sup_le hb ha)
      have pull : ¬ S ≤ W.comap (L 0).2 :=
        fun h => ha (Submodule.map_le_iff_le_comap.mpr h)
      obtain ⟨s,hs,hc⟩ := ih P (W.comap (L 0).2) pull
      have strict : B < B ⊔ A :=
        lt_of_le_not_ge le_sup_left (fun h => live (h.trans hb))
      have dim : rk B < rk (B ⊔ A) := by
        unfold rk
        first | exact Submodule.finrank_lt_finrank_of_lt strict | exact?
      refine ⟨Fin.cons false s, ?_, ?_⟩
      · change (L 0).2 (row v n P s) ∉ W
        exact hs
      · rw [omissions_cons]
        change 1 + omissions s + rk (Submodule.span ℚ {v}) ≤
          rk (B ⊔ A) + (loss v n P + (rk S - rk B))
        change omissions s + rk (Submodule.span ℚ {v}) ≤ rk S + loss v n P at hc
        omega
    · have pull : ¬ S ≤ W.comap (L 0).1 :=
        fun h => hb (Submodule.map_le_iff_le_comap.mpr h)
      obtain ⟨s,hs,hc⟩ := ih P (W.comap (L 0).1) pull
      have dim : rk B ≤ rk (B ⊔ A) := Submodule.finrank_mono le_sup_left
      refine ⟨Fin.cons true s, ?_, ?_⟩
      · change (L 0).1 (row v n P s) ∉ W
        exact hs
      · rw [omissions_cons]
        change 0 + omissions s + rk (Submodule.span ℚ {v}) ≤
          rk (B ⊔ A) + (loss v n P + (rk S - rk B))
        change omissions s + rk (Submodule.span ℚ {v}) ≤ rk S + loss v n P at hc
        omega

theorem flag_complete (v : V) (n : ℕ) (L : Layers V n) :
    Submodule.span ℚ
      {x | ∃ s : Cube (Fin n), x = row v n L s ∧
        omissions s + rk (Submodule.span ℚ {v}) ≤ rk (reach v n L) + loss v n L}
      = reach v n L := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨s,rfl,_⟩
    exact row_mem v n L s
  · by_contra hn
    obtain ⟨s, hs, hc⟩ := escape v n L _ hn
    exact hs (Submodule.subset_span ⟨s,rfl,hc⟩)

-- This update is exact at every rational threshold, even if both maps
-- have kernels. Thus any compression preserving every level is reusable
-- for all continuations, without reexamining discarded masks.
def level {α : Type*} (x : α → V) (c : α → ℚ) (t : ℚ) : Submodule ℚ V :=
  Submodule.span ℚ {v | ∃ i, t ≤ c i ∧ v = x i}

theorem level_step {α : Type*} (x : α → V) (c : α → ℚ)
    (A D : V →ₗ[ℚ] V) (w t : ℚ) :
    level (fun p : Bool × α => if p.1 then D (x p.2) else A (x p.2))
      (fun p => if p.1 then c p.2 + w else c p.2) t =
      (level x c (t-w)).map D ⊔ (level x c t).map A := by
  let R := level (fun p : Bool × α => if p.1 then D (x p.2) else A (x p.2))
      (fun p => if p.1 then c p.2 + w else c p.2) t
  change R = _
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨b,i⟩,hc,rfl⟩
    cases b with
    | false =>
      apply (le_sup_right : (level x c t).map A ≤
        (level x c (t-w)).map D ⊔ (level x c t).map A)
      exact ⟨x i, Submodule.subset_span ⟨i,hc,rfl⟩, rfl⟩
    | true =>
      apply (le_sup_left : (level x c (t-w)).map D ≤
        (level x c (t-w)).map D ⊔ (level x c t).map A)
      have h : t ≤ c i + w := hc
      exact ⟨x i, Submodule.subset_span ⟨i,by linarith,rfl⟩, rfl⟩
  · apply sup_le
    · apply Submodule.map_le_iff_le_comap.mpr
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change D (x i) ∈ R
      apply Submodule.subset_span
      exact ⟨(true,i), (show t ≤ c i + w by linarith), rfl⟩
    · apply Submodule.map_le_iff_le_comap.mpr
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change A (x i) ∈ R
      apply Submodule.subset_span
      exact ⟨(false,i),hi,rfl⟩

end
end ExpensiveRows
```
