import Mathlib

universe u

namespace Problem

noncomputable def symMonomialRaw (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin n → V) : SymmetricAlgebra ℂ V :=
  ∏ i : Fin n, SymmetricAlgebra.ι ℂ V (v i)

noncomputable def symPowSubmodule (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    Submodule ℂ (SymmetricAlgebra ℂ V) :=
  Submodule.span ℂ (Set.range (symMonomialRaw n V))

abbrev SymPow (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :=
  ↥(symPowSubmodule n V)

noncomputable def symMonomial (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin n → V) : SymPow n V :=
  ⟨symMonomialRaw n V v, Submodule.subset_span (Set.mem_range_self v)⟩

noncomputable def canonicalFormula (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin b → Fin a → V) : SymPow a (SymPow b V) := by
  classical
  exact
    ((a.factorial : ℂ) ^ b)⁻¹ •
      ∑ σ : Fin b → Equiv.Perm (Fin a),
        symMonomial a (SymPow b V)
          (fun i => symMonomial b V (fun j => v j ((σ j) i)))

def IsCanonicalMap (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)) : Prop :=
  ∀ v : Fin b → Fin a → V,
    μ (symMonomial b (SymPow a V) (fun j => symMonomial a V (v j))) =
      canonicalFormula a b V v

def P : Prop :=
  ∃ k : ℕ, ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (a b : ℕ),
    2 ≤ a → a ^ k + k ≤ b →
      ∃ μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
        IsCanonicalMap a b V μ ∧ Function.Surjective μ ∧
          ∀ ν : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
            IsCanonicalMap a b V ν → ν = μ


noncomputable def distinctCol {L R : Type*} (s : Finset L) (c : L → R) : ℂ := by
  classical
  exact if Set.InjOn c (↑s : Set L) then 1 else 0

inductive ColumnExpr {L : Type*} (R : Type*) [DecidableEq L] :
    Finset L → ((L → R) → ℂ) → Prop
  | one : ColumnExpr R ∅ 1
  | col (s : Finset L) : ColumnExpr R s (distinctCol s)
  | zero (s : Finset L) : ColumnExpr R s 0
  | add {s f g} : ColumnExpr R s f → ColumnExpr R s g → ColumnExpr R s (f + g)
  | smul {s f} (z : ℂ) : ColumnExpr R s f → ColumnExpr R s (z • f)
  | mul {s t f g} : Disjoint s t → ColumnExpr R s f → ColumnExpr R t g →
      ColumnExpr R (s ∪ t) (f * g)

noncomputable def matchCount {L R : Type*} (k : L) (s : Finset L) (c : L → R) : ℂ := by
  classical
  exact ∑ j ∈ s, if c j = c k then 1 else 0

theorem distinctCol_match {L R : Type*} [DecidableEq L] (k : L) (s : Finset L)
    (hk : k ∉ s) (c : L → R) :
    distinctCol s c * matchCount k s c = distinctCol s c - distinctCol (insert k s) c := by
  classical
  by_cases hs : Set.InjOn c (↑s : Set L)
  · by_cases hm : ∃ j ∈ s, c j = c k
    · obtain ⟨j,hj,he⟩ := hm
      have hb : ¬ Set.InjOn c (↑(insert k s) : Set L) := by
        intro h
        have hjk : j = k := h (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self k s) he
        exact hk (hjk ▸ hj)
      have hv : matchCount k s c = 1 := by
        unfold matchCount
        rw [Finset.sum_eq_single j]
        · simp [he]
        · intro l hl hlj
          exact if_neg (fun hl' => hlj (hs hl hj (hl'.trans he.symm)))
        · simp [hj]
      simp only [distinctCol, if_pos hs, if_neg hb, hv, mul_one, sub_zero]
    · have hnot (j) (hj : j ∈ s) : c j ≠ c k := fun h => hm ⟨j,hj,h⟩
      have hi : Set.InjOn c (↑(insert k s) : Set L) := by
        intro p hp q hq h
        rcases Finset.mem_insert.mp hp with hp' | hps <;>
          rcases Finset.mem_insert.mp hq with hq' | hqs
        · exact hp'.trans hq'.symm
        · exact (hnot q hqs (h.symm.trans (congrArg c hp'))).elim
        · exact (hnot p hps (h.trans (congrArg c hq'))).elim
        · exact hs hps hqs h
      have hv : matchCount k s c = 0 := Finset.sum_eq_zero (fun j hj => if_neg (hnot j hj))
      simp only [distinctCol, if_pos hs, if_pos hi, hv, mul_zero, sub_self]
  · have hb : ¬ Set.InjOn c (↑(insert k s) : Set L) :=
      fun hi => hs (hi.mono (by intro j hj; exact Finset.mem_insert_of_mem hj))
    simp only [distinctCol, if_neg hs, if_neg hb, zero_mul, sub_self]

theorem distinctCol_single {L R : Type*} (k : L) :
    distinctCol (R := R) {k} = 1 := by
  classical
  funext c
  simp [distinctCol]

theorem ColumnExpr.attach {L R : Type*} [DecidableEq L] {s : Finset L} {f : (L → R) → ℂ}
    (h : ColumnExpr R s f) (k : L) (hk : k ∉ s) :
    ColumnExpr R (insert k s) (f * matchCount k s) := by
  classical
  induction h with
  | one =>
    have he : matchCount (R := R) k ∅ = 0 := by funext c; simp [matchCount]
    rw [he, mul_zero]
    exact .zero _
  | col t =>
    have h₁ : ColumnExpr R (insert k t) (distinctCol t) := by
      simpa [distinctCol_single] using
        (ColumnExpr.mul (R := R) (s := {k}) (t := t) (by simpa using hk)
          (ColumnExpr.col {k}) (ColumnExpr.col t))
    have he : distinctCol (R := R) t * matchCount k t =
        distinctCol t + (-1 : ℂ) • distinctCol (insert k t) := by
      funext c
      simpa [sub_eq_add_neg] using distinctCol_match k t hk c
    rw [he]
    exact .add h₁ (.smul _ (.col _))
  | zero t => rw [zero_mul]; exact .zero _
  | add hf hg ihf ihg =>
    rw [add_mul]
    exact .add (ihf hk) (ihg hk)
  | smul z hf ih =>
    rw [smul_mul_assoc]
    exact .smul z (ih hk)
  | @mul s t f g hd hf hg ihf ihg =>
    have hks : k ∉ s := fun h => hk (Finset.mem_union_left _ h)
    have hkt : k ∉ t := fun h => hk (Finset.mem_union_right _ h)
    have h₁ : ColumnExpr R (insert k (s ∪ t)) ((f * matchCount k s) * g) := by
      simpa only [Finset.insert_union] using
        (ColumnExpr.mul (show Disjoint (insert k s) t by simp [hkt, hd]) (ihf hks) hg)
    have h₂ : ColumnExpr R (insert k (s ∪ t)) (f * (g * matchCount k t)) := by
      simpa only [Finset.union_insert] using
        (ColumnExpr.mul (show Disjoint s (insert k t) by simp [hks, hd]) hf (ihg hkt))
    have he : (f * g) * matchCount k (s ∪ t) =
        (f * matchCount k s) * g + f * (g * matchCount k t) := by
      funext c
      simp only [Pi.mul_apply, Pi.add_apply, matchCount, Finset.sum_union hd]
      ring
    rw [he]
    exact .add h₁ h₂

noncomputable def monoCol {L R : Type*} (s : Finset L) (c : L → R) : ℂ := by
  classical
  exact if ∀ p ∈ s, ∀ q ∈ s, c p = c q then 1 else 0

theorem ColumnExpr.monoCol_mem {L R : Type*} [DecidableEq L] (s : Finset L) :
    ColumnExpr R s (monoCol s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : monoCol (R := R) (∅ : Finset L) = 1 := by funext c; simp [monoCol]
    rw [he]
    exact .one
  | @insert k s hk ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa [show monoCol (R := R) {k} = 1 by funext c; simp [monoCol], distinctCol_single]
        using (ColumnExpr.col (R := R) {k})
    have hn : (s.card : ℂ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
    have he : monoCol (R := R) (insert k s) =
        (s.card : ℂ)⁻¹ • (monoCol s * matchCount k s) := by
      funext c
      simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      by_cases hall : ∀ p ∈ insert k s, ∀ q ∈ insert k s, c p = c q
      · have ho : ∀ p ∈ s, ∀ q ∈ s, c p = c q := fun p hp q hq =>
          hall p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq)
        have hm : matchCount k s c = (s.card : ℂ) := by
          unfold matchCount
          calc
            _ = ∑ _j ∈ s, (1 : ℂ) := Finset.sum_congr rfl fun j hj =>
              if_pos (hall j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_self k s))
            _ = _ := by simp
        simp only [monoCol, if_pos hall, if_pos ho, hm, one_mul, inv_mul_cancel₀ hn]
      · by_cases ho : ∀ p ∈ s, ∀ q ∈ s, c p = c q
        · have hnot (j) (hj : j ∈ s) : c j ≠ c k := by
            intro h
            apply hall
            have H (l) (hl : l ∈ insert k s) : c l = c k := by
              rcases Finset.mem_insert.mp hl with hl' | hls
              · exact congrArg c hl'
              · exact (ho l hls j hj).trans h
            exact fun p hp q hq => (H p hp).trans (H q hq).symm
          have hm : matchCount k s c = 0 :=
            Finset.sum_eq_zero fun j hj => if_neg (hnot j hj)
          simp only [monoCol, if_neg hall, if_pos ho, hm, mul_zero]
        · simp only [monoCol, if_neg hall, if_neg ho, zero_mul, mul_zero]
    rw [he]
    exact .smul _ (ih.attach k hk)

noncomputable def weakCol {L R I : Type*} (g : L → I) (s : Finset L) (c : L → R) : ℂ := by
  classical
  exact if ∀ p ∈ s, ∀ q ∈ s, g p = g q → c p = c q then 1 else 0

theorem weakCol_union {L R I : Type*} [DecidableEq L] (g : L → I) (s t : Finset L)
    (h : ∀ p ∈ s, ∀ q ∈ t, g p ≠ g q) :
    weakCol (R := R) g (s ∪ t) = weakCol g s * weakCol g t := by
  classical
  funext c
  let ok (v : Finset L) := ∀ p ∈ v, ∀ q ∈ v, g p = g q → c p = c q
  have he : ok (s ∪ t) ↔ ok s ∧ ok t := by
    constructor
    · intro hu
      exact ⟨fun p hp q hq => hu p (Finset.mem_union_left t hp) q (Finset.mem_union_left t hq),
        fun p hp q hq => hu p (Finset.mem_union_right s hp) q (Finset.mem_union_right s hq)⟩
    · rintro ⟨hs, ht⟩ p hp q hq hpq
      rcases Finset.mem_union.mp hp with hp' | hp' <;>
        rcases Finset.mem_union.mp hq with hq' | hq'
      · exact hs p hp' q hq' hpq
      · exact (h p hp' q hq' hpq).elim
      · exact (h q hq' p hp' hpq.symm).elim
      · exact ht p hp' q hq' hpq
  change (if ok (s ∪ t) then (1 : ℂ) else 0) =
    (if ok s then 1 else 0) * (if ok t then 1 else 0)
  by_cases hs : ok s <;> by_cases ht : ok t <;> simp [he, hs, ht]

theorem ColumnExpr.weakCol_mem {L R I : Type*} [DecidableEq L] (g : L → I) (s : Finset L) :
    ColumnExpr R s (weakCol g s) := by
  classical
  let part (t : Finset I) := s.filter fun p => g p ∈ t
  have main (t : Finset I) : ColumnExpr R (part t) (weakCol g (part t)) := by
    induction t using Finset.induction_on with
    | empty =>
      have he : weakCol (R := R) g ∅ = 1 := by funext c; simp [weakCol]
      simpa [part, he] using (ColumnExpr.one (L := L) (R := R))
    | @insert i t hi ih =>
      let v := s.filter fun p => g p = i
      have hv (p) (hp : p ∈ v) : g p = i := (Finset.mem_filter.mp hp).2
      have hsep (p) (hp : p ∈ v) (q) (hq : q ∈ part t) : g p ≠ g q := by
        intro he
        exact hi ((hv p hp) ▸ (he.symm ▸ (Finset.mem_filter.mp hq).2))
      have hd : Disjoint v (part t) := Finset.disjoint_left.mpr fun p hp hq => hsep p hp p hq rfl
      have hunion : part (insert i t) = v ∪ part t := by
        ext p
        simp [part, v, and_or_left]
      have hm : weakCol (R := R) g v = monoCol v := by
        funext c
        have he : (∀ p ∈ v, ∀ q ∈ v, g p = g q → c p = c q) ↔
            ∀ p ∈ v, ∀ q ∈ v, c p = c q :=
          ⟨fun hh p hp q hq => hh p hp q hq ((hv p hp).trans (hv q hq).symm),
            fun hh p hp q hq _ => hh p hp q hq⟩
        simp only [weakCol, monoCol, he]
      rw [hunion, weakCol_union g v (part t) hsep, hm]
      exact .mul hd (ColumnExpr.monoCol_mem v) ih
  have hh : part (s.image g) = s := Finset.filter_true_of_mem fun p hp =>
    Finset.mem_image_of_mem g hp
  simpa only [hh] using main (s.image g)



end Problem
