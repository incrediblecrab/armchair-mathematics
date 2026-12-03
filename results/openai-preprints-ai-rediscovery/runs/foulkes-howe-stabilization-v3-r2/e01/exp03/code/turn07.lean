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

noncomputable def kernelPairs {L R : Type*} (s : Finset L) (c : L → R) :
    Finset (L × L) := by
  classical
  exact (s ×ˢ s).filter fun ij => c ij.1 = c ij.2

theorem kernelPairs_subset_iff {L R I : Type*} (s : Finset L) (g : L → I) (c : L → R) :
    kernelPairs s g ⊆ kernelPairs s c ↔ ∀ i ∈ s, ∀ j ∈ s, g i = g j → c i = c j := by
  classical
  constructor
  · intro h i hi j hj hij
    have hh : (i,j) ∈ kernelPairs s g := by simp [kernelPairs, hi, hj, hij]
    exact (Finset.mem_filter.mp (h hh)).2
  · intro h ij hij
    obtain ⟨hmem, he⟩ := Finset.mem_filter.mp hij
    exact Finset.mem_filter.mpr ⟨hmem, h _ (Finset.mem_product.mp hmem).1 _
      (Finset.mem_product.mp hmem).2 he⟩

noncomputable def exactKernelCol {L R : Type*} (s : Finset L) (k : Finset (L × L))
    (c : L → R) : ℂ := by
  classical
  exact if k = kernelPairs s c then 1 else 0

theorem exactKernelCol_mem_of_weak {L R : Type*} [Fintype L] [Fintype R]
    (s : Finset L) (M : Submodule ℂ ((L → R) → ℂ))
    (hw : ∀ g : L → R, weakCol g s ∈ M)
    (k : Finset (L × L)) : exactKernelCol (R := R) s k ∈ M := by
  classical
  let keys := Finset.univ.image (kernelPairs (R := R) s)
  have hkey (c : L → R) : kernelPairs s c ∈ keys := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let U := s ×ˢ s
  have hbound {q : Finset (L × L)} (hq : q ∈ keys) : q.card ≤ U.card := by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have main (n : ℕ) : ∀ q ∈ keys, U.card - q.card = n → exactKernelCol (R := R) s q ∈ M := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro q hq hn
      obtain ⟨g, _, hg⟩ := Finset.mem_image.mp hq
      let bigger := keys.filter fun r => q < r
      let W (c : L → R) : ℂ := if q ⊆ kernelPairs s c then 1 else 0
      have hW : W ∈ M := by
        have hfun : W = weakCol (R := R) g s := by
          funext c
          by_cases h : q ⊆ kernelPairs s c
          · have h' := (kernelPairs_subset_iff s g c).mp (hg ▸ h)
            simp only [W, weakCol, if_pos h, if_pos h']
          · have h' := mt (kernelPairs_subset_iff s g c).mpr (show ¬ kernelPairs s g ⊆ kernelPairs s c by rwa [hg])
            simp only [W, weakCol, if_neg h, if_neg h']
        exact hfun ▸ hw g
      have hsum : (∑ r ∈ bigger, exactKernelCol (R := R) s r) ∈ M := by
        apply M.sum_mem
        intro r hr
        obtain ⟨hr', hlt⟩ := Finset.mem_filter.mp hr
        have hcard := Finset.card_lt_card hlt
        have hb := hbound hr'
        exact ih (U.card - r.card) (by omega) r hr' rfl
      have he : exactKernelCol (R := R) s q =
          W - ∑ r ∈ bigger, exactKernelCol (R := R) s r := by
        funext c
        have hs : (∑ r ∈ bigger, exactKernelCol (R := R) s r) c =
            if kernelPairs s c ∈ bigger then 1 else 0 := by
          simp [Finset.sum_apply, exactKernelCol]
        rw [Pi.sub_apply, hs]
        by_cases heq : q = kernelPairs s c
        · simp [W, exactKernelCol, bigger, heq]
        · by_cases hle : q ⊆ kernelPairs s c
          · have hlt : q < kernelPairs s c := lt_of_le_of_ne hle heq
            simp [W, exactKernelCol, bigger, hkey, hlt, heq, hle]
          · have hlt : ¬ q < kernelPairs s c := fun h => hle h.le
            simp [W, exactKernelCol, bigger, hlt, heq, hle]
      rw [he]
      exact M.sub_mem hW hsum
  by_cases hk : k ∈ keys
  · exact main _ k hk rfl
  · have he : exactKernelCol (R := R) s k = 0 := by
      funext c
      have hne : k ≠ kernelPairs s c := fun h => hk (h ▸ hkey c)
      simp [exactKernelCol, hne]
    rw [he]
    exact M.zero_mem

noncomputable def packingCol {L R : Type*} (s : Finset L) (p : L → L) (c : L → R) : ℂ := by
  classical
  exact if Set.InjOn (fun i => (p i, c i)) (↑s : Set L) then 1 else 0

def packingSpan {L : Type*} (R : Type*) (s : Finset L) :
    Submodule ℂ ((L → R) → ℂ) :=
  Submodule.span ℂ {f | ∃ p : L → L, (∀ i ∈ s, p i ∈ s) ∧ f = packingCol s p}

theorem packingSpan_mul {L R : Type*} [DecidableEq L] {s t : Finset L}
    (hd : Disjoint s t) {f g : (L → R) → ℂ} (hf : f ∈ packingSpan R s)
    (hg : g ∈ packingSpan R t) : f * g ∈ packingSpan R (s ∪ t) := by
  classical
  induction hf using Submodule.span_induction with
  | zero => simpa using (packingSpan R (s ∪ t)).zero_mem
  | add f₁ f₂ _ _ ih₁ ih₂ => simpa [add_mul] using (packingSpan R _).add_mem ih₁ ih₂
  | smul z f _ ih => simpa [smul_mul_assoc] using (packingSpan R _).smul_mem z ih
  | mem f hf =>
    obtain ⟨p,hp,rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | zero => simpa using (packingSpan R (s ∪ t)).zero_mem
    | add g₁ g₂ _ _ ih₁ ih₂ => simpa [mul_add] using (packingSpan R _).add_mem ih₁ ih₂
    | smul z g _ ih => simpa [mul_smul_comm] using (packingSpan R _).smul_mem z ih
    | mem g hg =>
      obtain ⟨q,hq,rfl⟩ := hg
      let u (i : L) := if i ∈ s then p i else q i
      have hus (i) (hi : i ∈ s) : u i = p i := if_pos hi
      have hut (i) (hi : i ∈ t) : u i = q i :=
        if_neg fun hs => Finset.disjoint_left.mp hd hs hi
      apply Submodule.subset_span
      refine ⟨u, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_union.mp hi with hs | ht
        · rw [hus i hs]
          exact Finset.mem_union_left _ (hp i hs)
        · rw [hut i ht]
          exact Finset.mem_union_right _ (hq i ht)
      · funext c
        have he : Set.InjOn (fun i => (u i, c i)) (↑(s ∪ t) : Set L) ↔
            Set.InjOn (fun i => (p i, c i)) (↑s : Set L) ∧
            Set.InjOn (fun i => (q i, c i)) (↑t : Set L) := by
          constructor
          · intro h
            constructor
            · intro i hi j hj hij
              apply h (Finset.mem_union_left _ hi) (Finset.mem_union_left _ hj)
              simpa only [hus i hi, hus j hj] using hij
            · intro i hi j hj hij
              apply h (Finset.mem_union_right _ hi) (Finset.mem_union_right _ hj)
              simpa only [hut i hi, hut j hj] using hij
          · rintro ⟨h₁,h₂⟩ i hi j hj hij
            have hij' : u i = u j := congrArg Prod.fst hij
            rcases Finset.mem_union.mp hi with hi | hi <;>
              rcases Finset.mem_union.mp hj with hj | hj
            · exact h₁ hi hj (by simpa only [hus i hi, hus j hj] using hij)
            · have he' : p i = q j := by simpa only [hus i hi, hut j hj] using hij'
              exact (Finset.disjoint_left.mp hd (hp i hi) (he' ▸ hq j hj)).elim
            · have he' : p j = q i := by simpa only [hut i hi, hus j hj] using hij'.symm
              exact (Finset.disjoint_left.mp hd (hp j hj) (he' ▸ hq i hi)).elim
            · exact h₂ hi hj (by simpa only [hut i hi, hut j hj] using hij)
        simp only [Pi.mul_apply, packingCol, he]
        split_ifs <;> simp_all

theorem ColumnExpr.packed {L R : Type*} [DecidableEq L] {s : Finset L} {f : (L → R) → ℂ}
    (h : ColumnExpr R s f) : f ∈ packingSpan R s := by
  classical
  induction h with
  | one =>
    apply Submodule.subset_span
    exact ⟨id, by simp, by funext c; simp [packingCol]⟩
  | col s =>
    apply Submodule.subset_span
    rcases s.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
    · exact ⟨id, by simp, by funext c; simp [distinctCol, packingCol]⟩
    · refine ⟨fun _ => j, fun _ _ => hj, ?_⟩
      funext c
      have he : Set.InjOn (fun i => (j,c i)) (↑s : Set L) ↔ Set.InjOn c (↑s : Set L) :=
        ⟨fun h i hi k hk heq => h hi hk (Prod.ext rfl heq),
         fun h i hi k hk heq => h hi hk (congrArg Prod.snd heq)⟩
      simp only [packingCol, distinctCol, he]
  | zero s => exact (packingSpan R s).zero_mem
  | add _ _ h₁ h₂ => exact (packingSpan R _).add_mem h₁ h₂
  | smul z _ ih => exact (packingSpan R _).smul_mem z ih
  | mul hd _ _ h₁ h₂ => exact packingSpan_mul hd h₁ h₂

noncomputable def colorSumLm {C A : Type*} [Fintype C] [AddCommGroup A] [Module ℂ A]
    (z : C → A) : (C → ℂ) →ₗ[ℂ] A where
  toFun f := ∑ c, f c • z c
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' t f := by simp [Finset.smul_sum, smul_smul]

theorem isolate_coloring {L R A : Type*} [Fintype L] [Fintype R] [DecidableEq L]
    [AddCommGroup A] [Module ℂ A] (N : Submodule ℂ A) (z : (L → R) → A) (d : L → R)
    (hp : ∀ p : L → L, (∑ c, packingCol Finset.univ p c • z c) ∈ N)
    (hz : ∀ c, kernelPairs Finset.univ d = kernelPairs Finset.univ c → z c = z d) :
    z d ∈ N := by
  classical
  let M := N.comap (colorSumLm z)
  have hle : packingSpan R (Finset.univ : Finset L) ≤ M := by
    apply Submodule.span_le.mpr
    rintro f ⟨p,_,rfl⟩
    exact hp p
  let k := kernelPairs Finset.univ d
  have hsum : (∑ c, exactKernelCol Finset.univ k c • z c) ∈ N :=
    exactKernelCol_mem_of_weak _ M (fun g => hle (ColumnExpr.weakCol_mem (R := R) g _).packed) k
  let t := Finset.univ.filter fun c : L → R => k = kernelPairs Finset.univ c
  have hd : d ∈ t := by simp [t, k]
  have hn : (t.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr ⟨d,hd⟩)
  have he : (∑ c, exactKernelCol Finset.univ k c • z c) = (t.card : ℂ) • z d := by
    calc
      _ = ∑ c ∈ t, z d := by
        rw [show t = _ from (rfl : t = Finset.univ.filter (fun c : L → R => k = kernelPairs Finset.univ c)),
          Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro c _
        by_cases h : k = kernelPairs Finset.univ c
        · simp [exactKernelCol, h, hz c h]
        · simp [exactKernelCol, h]
      _ = _ := by rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
  rw [he] at hsum
  simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using N.smul_mem (t.card : ℂ)⁻¹ hsum

noncomputable def packedTable {L : Type*} [Fintype L] {a b : ℕ}
    {V : Type u} [AddCommGroup V] (p : L → Fin b) (y : L → V)
    (t : Fin b → V) (c : L → Fin a) (j : Fin b) (i : Fin a) : V := by
  classical
  exact t j + ∑ l, if p l = j ∧ c l = i then y l - t j else 0

noncomputable def packedWeight {L : Type*} {a b : ℕ} (p : L → Fin b)
    (c : L → Fin a) : ℂ := by
  classical
  exact if Function.Injective (fun l => (p l, c l)) then 1 else 0

noncomputable def packedOut {L : Type*} [Fintype L] {a b : ℕ}
    {V : Type u} [AddCommGroup V] [Module ℂ V] (p : L → Fin b) (y : L → V)
    (t : Fin b → V) (c : L → Fin a) : SymPow a (SymPow b V) :=
  symMonomial a (SymPow b V) (fun i => symMonomial b V (fun j => packedTable p y t c j i))

theorem packedTable_sum_mem_range {L : Type*} [Fintype L] [DecidableEq L] (a b : ℕ)
    (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))
    (hμ : IsCanonicalMap a b V μ) (p : L → Fin b) (y : L → V) (t : Fin b → V) :
    (∑ c : L → Fin a, packedWeight p c • packedOut p y t c) ∈ LinearMap.range μ := by
  classical
  let T := packedTable (a := a) p y t
  let out := packedOut (a := a) p y t
  let inp (c : L → Fin a) := symMonomial b (SymPow a V)
    (fun j => symMonomial a V (T c j))
  let e (σ : Fin b → Equiv.Perm (Fin a)) : Equiv.Perm (L → Fin a) :=
    Equiv.piCongrRight fun l : L => (σ (p l)).symm
  have he (σ) (c : L → Fin a) (l : L) : e σ c l = (σ (p l)).symm (c l) := rfl
  have ht (σ : Fin b → Equiv.Perm (Fin a)) (c : L → Fin a) (j : Fin b) (i : Fin a) :
      T c j (σ j i) = T (e σ c) j i := by
    unfold T packedTable
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    have hh : (p l = j ∧ c l = σ j i) ↔ (p l = j ∧ e σ c l = i) := by
      constructor
      · rintro ⟨hj,hc⟩
        exact ⟨hj, by rw [he, hj, hc, Equiv.symm_apply_apply]⟩
      · rintro ⟨hj,hc⟩
        rw [he, hj] at hc
        exact ⟨hj, by simpa using congrArg (σ j) hc⟩
    simp only [hh]
  have hw (σ) (c : L → Fin a) : packedWeight p (e σ c) = packedWeight p c := by
    have hh : Function.Injective (fun l => (p l, e σ c l)) ↔
        Function.Injective (fun l => (p l, c l)) := by
      constructor
      · intro h l m hlm
        have h₁ : p l = p m := congrArg Prod.fst hlm
        have h₂ : c l = c m := congrArg Prod.snd hlm
        exact h (Prod.ext h₁ (by simp only [he, h₁, h₂]))
      · intro h l m hlm
        have h₁ : p l = p m := congrArg Prod.fst hlm
        have h₂ : e σ c l = e σ c m := congrArg Prod.snd hlm
        apply h
        apply Prod.ext h₁
        have h₃ : (σ (p m)).symm (c l) = (σ (p m)).symm (c m) := by
          simpa only [he, h₁] using h₂
        exact (σ (p m)).symm.injective h₃
    simp only [packedWeight, hh]
  let d : ℂ := (a.factorial : ℂ) ^ b
  have hmap (c : L → Fin a) : μ (inp c) =
      d⁻¹ • ∑ σ : Fin b → Equiv.Perm (Fin a), out (e σ c) := by
    rw [show μ (inp c) = canonicalFormula a b V (T c) from hμ (T c)]
    unfold canonicalFormula
    change d⁻¹ • (∑ σ : Fin b → Equiv.Perm (Fin a), symMonomial a (SymPow b V)
      (fun i => symMonomial b V (fun j => T c j (σ j i)))) =
      d⁻¹ • (∑ σ : Fin b → Equiv.Perm (Fin a), out (e σ c))
    simp only [ht]
    <;> rfl
  have hsum (σ) : (∑ c, packedWeight p c • out (e σ c)) =
      ∑ c, packedWeight p c • out c := by
    calc
      _ = ∑ c, packedWeight p (e σ c) • out (e σ c) := by simp only [hw]
      _ = _ := Equiv.sum_comp (e σ) (fun c => packedWeight p c • out c)
  have hc : (Fintype.card (Fin b → Equiv.Perm (Fin a)) : ℂ) = d := by
    simp [Fintype.card_fun, Fintype.card_perm, d]
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have hswap (c : L → Fin a) : packedWeight p c • (d⁻¹ • ∑ σ, out (e σ c)) =
      d⁻¹ • ∑ σ, packedWeight p c • out (e σ c) := by
    rw [smul_comm (packedWeight p c) d⁻¹, Finset.smul_sum (packedWeight p c)]
  refine ⟨∑ c, packedWeight p c • inp c, ?_⟩
  change μ (∑ c, packedWeight p c • inp c) = ∑ c, packedWeight p c • out c
  simp only [map_sum, map_smul, hmap, hswap]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    hc, smul_smul, inv_mul_cancel₀ hd, one_smul]

theorem packedTable_row_product {L : Type*} [Fintype L] {a b : ℕ}
    (V : Type u) [AddCommGroup V] [Module ℂ V]
    (p : L → Fin b) (y : L → V) (t : Fin b → V) (c : L → Fin a)
    (D : Finset (Fin b)) (x : V) (hp : ∀ l, p l ∈ D) (ht : ∀ j ∈ D, t j = x)
    (hv : Function.Injective fun l => (p l, c l)) (i : Fin a) :
    symMonomialRaw b V (fun j => packedTable p y t c j i) =
      (∏ j ∈ Finset.univ \ D, SymmetricAlgebra.ι ℂ V (t j)) *
      ((SymmetricAlgebra.ι ℂ V x) ^ (D.card - (Finset.univ.filter (fun l => c l = i)).card) *
       ∏ l ∈ Finset.univ.filter (fun l => c l = i), SymmetricAlgebra.ι ℂ V (y l)) := by
  classical
  let s := Finset.univ.filter fun l => c l = i
  let K := s.image p
  let M (j) := SymmetricAlgebra.ι ℂ V (packedTable p y t c j i)
  have hrow {l} (hl : l ∈ s) : c l = i := (Finset.mem_filter.mp hl).2
  have hi : Set.InjOn p (↑s : Set L) := by
    intro l hl m hm h
    exact hv (Prod.ext h ((hrow hl).trans (hrow hm).symm))
  have hKD : K ⊆ D := by
    intro j hj
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hj
    exact hp l
  have hKcard : K.card = s.card := Finset.card_image_of_injOn hi
  have hempty (j) (hj : j ∉ K) : packedTable p y t c j i = t j := by
    unfold packedTable
    rw [Finset.sum_eq_zero, add_zero]
    intro l _
    apply if_neg
    rintro ⟨hl,hc⟩
    exact hj (Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, hl⟩)
  have hocc (l) (hl : l ∈ s) : packedTable p y t c (p l) i = y l := by
    unfold packedTable
    rw [Finset.sum_eq_single l]
    · simp [hrow hl]
    · intro m _ hml
      apply if_neg
      rintro ⟨h₁,h₂⟩
      exact hml (hv (Prod.ext h₁ (h₂.trans (hrow hl).symm)))
    · simp
  have split (A B : Finset (Fin b)) (h : A ⊆ B) :
      (∏ j ∈ B, M j) = (∏ j ∈ B \ A, M j) * ∏ j ∈ A, M j :=
    (Finset.prod_sdiff h).symm
  have hout : (∏ j ∈ Finset.univ \ D, M j) =
      ∏ j ∈ Finset.univ \ D, SymmetricAlgebra.ι ℂ V (t j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [M, hempty j (fun h => (Finset.mem_sdiff.mp hj).2 (hKD h))]
  have hh : (∏ j ∈ D \ K, M j) = SymmetricAlgebra.ι ℂ V x ^ (D.card - s.card) := by
    calc
      _ = ∏ _j ∈ D \ K, SymmetricAlgebra.ι ℂ V x := by
        apply Finset.prod_congr rfl
        intro j hj
        obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hj
        simp only [M, hempty j h₂, ht j h₁]
      _ = _ := by simp [Finset.card_sdiff_of_subset hKD, hKcard]
  have hk : (∏ j ∈ K, M j) = ∏ l ∈ s, SymmetricAlgebra.ι ℂ V (y l) := by
    unfold K
    rw [Finset.prod_image hi]
    apply Finset.prod_congr rfl
    intro l hl
    simp only [M, hocc l hl]
  change (∏ j ∈ Finset.univ, M j) = _
  rw [split D Finset.univ (Finset.subset_univ _), split K D hKD, hout, hh, hk]

theorem packedOut_agree {L : Type*} [Fintype L] {a b : ℕ}
    {V : Type u} [AddCommGroup V] [Module ℂ V]
    (p q : L → Fin b) (y : L → V) (t : Fin b → V) (c : L → Fin a)
    (D : Finset (Fin b)) (x : V) (hp : ∀ l, p l ∈ D) (hq : ∀ l, q l ∈ D)
    (ht : ∀ j ∈ D, t j = x)
    (hi : Function.Injective fun l => (p l, c l)) (hj : Function.Injective fun l => (q l, c l)) :
    packedOut p y t c = packedOut q y t c := by
  apply congrArg (symMonomial a (SymPow b V))
  funext i
  apply Subtype.ext
  exact (packedTable_row_product V p y t c D x hp ht hi i).trans
    (packedTable_row_product V q y t c D x hq ht hj i).symm

theorem packedOut_perm {L : Type*} [Fintype L] {a b : ℕ}
    {V : Type u} [AddCommGroup V] [Module ℂ V]
    (p : L → Fin b) (y : L → V) (t : Fin b → V) (c d : L → Fin a)
    (τ : Equiv.Perm (Fin a)) (h : ∀ l, c l = τ (d l)) :
    packedOut p y t c = packedOut p y t d := by
  let row (g : L → Fin a) (i : Fin a) := symMonomial b V (fun j => packedTable p y t g j i)
  have hh (i : Fin a) : row c (τ i) = row d i := by
    have hcell (j : Fin b) : packedTable p y t c j (τ i) = packedTable p y t d j i := by
      simp only [packedTable, h, τ.injective.eq_iff]
    simp only [row, hcell]
  apply Subtype.ext
  change (∏ i, SymmetricAlgebra.ι ℂ (SymPow b V) (row c i)) =
    ∏ i, SymmetricAlgebra.ι ℂ (SymPow b V) (row d i)
  calc
    _ = ∏ i, SymmetricAlgebra.ι ℂ (SymPow b V) (row c (τ i)) :=
      (Equiv.prod_comp τ (fun i => SymmetricAlgebra.ι ℂ (SymPow b V) (row c i))).symm
    _ = _ := by simp only [hh]

theorem shared_columns_mem_range (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ha : 2 ≤ a) (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))
    (hμ : IsCanonicalMap a b V μ) (w : Fin a → Fin b → V)
    (S C : Finset (Fin b)) (x : V) (hd : Disjoint S C)
    (hc : ∀ j : Fin b, j ∉ S → ∀ i i' : Fin a, w i j = w i' j)
    (hx : ∀ j ∈ C, ∀ i : Fin a, w i j = x)
    (hn : (a - 1) * S.card ≤ C.card) :
    symMonomial a (SymPow b V) (fun i => symMonomial b V (w i)) ∈ LinearMap.range μ := by
  classical
  let L := Fin a × ↥S
  let D := S ∪ C
  have hcard : Fintype.card L ≤ Fintype.card ↥D := by
    simp only [L, D, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      Finset.card_union_of_disjoint hd]
    calc
      a * S.card = (a - 1 + 1) * S.card := congrArg (· * S.card) (by omega)
      _ = (a - 1) * S.card + S.card := Nat.succ_mul _ _
      _ ≤ _ := by omega
  let incl : Fin (Fintype.card L) ↪ Fin (Fintype.card ↥D) :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩,
      fun i j h => Fin.ext (congrArg Fin.val h)⟩
  let e : L ↪ ↥D := ((Fintype.equivFin L).toEmbedding.trans incl).trans
    (Fintype.equivFin ↥D).symm.toEmbedding
  let q (l : L) : Fin b := (e l).val
  have hq : Function.Injective q := Subtype.val_injective.comp e.injective
  have hqD (l : L) : q l ∈ D := (e l).property
  let old (l : L) : Fin b := l.2.val
  let d (l : L) : Fin a := l.1
  let y (l : L) := w l.1 l.2.val
  let i₀ : Fin a := ⟨0, by omega⟩
  let t (j : Fin b) := if j ∈ D then x else w i₀ j
  have ht (j) (hj : j ∈ D) : t j = x := if_pos hj
  let z := packedOut (a := a) q y t
  have hiq (c : L → Fin a) : Function.Injective (fun l => (q l,c l)) :=
    fun l m h => hq (congrArg Prod.fst h)
  have hpack (p : L → L) : (∑ c, packingCol Finset.univ p c • z c) ∈ LinearMap.range μ := by
    let r (l : L) := q (p l)
    have hh := packedTable_sum_mem_range a b V μ hμ r y t
    have heq : (∑ c : L → Fin a, packingCol Finset.univ p c • z c) =
        ∑ c : L → Fin a, packedWeight r c • packedOut r y t c := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases hi : Function.Injective (fun l : L => (p l,c l))
      · have hb : Set.InjOn (fun l => (p l,c l)) (↑(Finset.univ : Finset L) : Set L) :=
          hi.injOn
        have hr : Function.Injective (fun l : L => (r l,c l)) :=
          fun l m h => hi (Prod.ext (hq (congrArg Prod.fst h)) (congrArg Prod.snd h))
        simp only [packingCol, if_pos hb, packedWeight, if_pos hr, one_smul]
        exact packedOut_agree q r y t c D x hqD (fun l => hqD (p l)) ht (hiq c) hr
      · have hb : ¬ Set.InjOn (fun l => (p l,c l)) (↑(Finset.univ : Finset L) : Set L) :=
          fun h => hi (fun l m he => h (Finset.mem_univ l) (Finset.mem_univ m) he)
        have hr : ¬ Function.Injective (fun l : L => (r l,c l)) :=
          fun h => hi (fun l m he => h (Prod.ext (congrArg q (congrArg Prod.fst he))
            (congrArg Prod.snd he)))
        simp only [packingCol, if_neg hb, packedWeight, if_neg hr, zero_smul]
    rw [heq]
    exact hh
  have horbit (c : L → Fin a) (hk : kernelPairs Finset.univ d = kernelPairs Finset.univ c) :
      z c = z d := by
    have heq (l m : L) : d l = d m ↔ c l = c m :=
      ⟨(kernelPairs_subset_iff _ d c).mp hk.le l (Finset.mem_univ _) m (Finset.mem_univ _),
       (kernelPairs_subset_iff _ c d).mp hk.symm.le l (Finset.mem_univ _) m (Finset.mem_univ _)⟩
    rcases S.eq_empty_or_nonempty with hempty | ⟨j,hj⟩
    · apply congrArg z
      funext l
      exfalso
      have h : l.2.val ∈ S := l.2.property
      simpa [hempty] using h
    let rep (i : Fin a) : L := (i,⟨j,hj⟩)
    let f (i : Fin a) := c (rep i)
    have hf : Function.Injective f := fun i i' he => (heq (rep i) (rep i')).mpr he
    let τ : Equiv.Perm (Fin a) := Equiv.ofBijective f ⟨hf, by
      first | exact Finite.surjective_of_injective hf | exact (Finite.injective_iff_surjective).mp hf
            | exact?⟩
    exact packedOut_perm q y t c d τ (fun l => (heq l (rep (d l))).mp rfl)
  have hz := isolate_coloring (LinearMap.range μ) z d hpack horbit
  have hold (l : L) : old l ∈ D := Finset.mem_union_left _ l.2.property
  have hio : Function.Injective (fun l : L => (old l,d l)) := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    exact Prod.ext (congrArg Prod.snd h) (Subtype.ext (congrArg Prod.fst h))
  have hmove : z d = packedOut old y t d :=
    packedOut_agree q old y t d D x hqD hold ht (hiq d) hio
  have hcell (j : Fin b) (i : Fin a) : packedTable old y t d j i = w i j := by
    unfold packedTable
    by_cases hj : j ∈ S
    · let l : L := (i,⟨j,hj⟩)
      rw [Finset.sum_eq_single l]
      · simp [l, old, d, y]
      · intro m _ hml
        apply if_neg
        rintro ⟨h₁,h₂⟩
        exact hml (hio (show (old m,d m) = (old l,d l) from Prod.ext h₁ h₂))
      · simp
    · have hn' (l : L) : old l ≠ j := fun he => hj (he ▸ l.2.property)
      simp only [hn', false_and, if_false, Finset.sum_const_zero, add_zero]
      by_cases hD : j ∈ D
      · have hC : j ∈ C := (Finset.mem_union.mp hD).resolve_left hj
        exact (ht j hD).trans (hx j hC i).symm
      · exact (if_neg hD : t j = w i₀ j).trans (hc j hj i₀ i)
  have horig : packedOut old y t d = symMonomial a (SymPow b V) (fun i => symMonomial b V (w i)) := by
    simp only [packedOut, hcell]
  rw [hmove, horig] at hz
  exact hz



end Problem
