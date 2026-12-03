```lean
private abbrev scFun (ι : Type) (a : ℕ) := (ι → Fin a) → ℂ

private noncomputable def scJ {ι : Type} {a : ℕ} (T : Finset ι) : scFun ι a := by
  classical
  exact fun c => if Set.InjOn c (T : Set ι) then 1 else 0

private noncomputable def scM {ι : Type} {a : ℕ} (k : ι) (T : Finset ι) : scFun ι a :=
  fun c => ∑ j ∈ T, if c j = c k then (1 : ℂ) else 0

private inductive scPack {ι : Type} [DecidableEq ι] {a : ℕ} :
    Finset ι → scFun ι a → Prop
  | nil : scPack ∅ 1
  | block {B T : Finset ι} {g : scFun ι a} :
      scPack B g → Disjoint B T → scPack (B ∪ T) (g * scJ T)

private def scSpan {ι : Type} [DecidableEq ι] (a : ℕ) (B : Finset ι) :
    Submodule ℂ (scFun ι a) := Submodule.span ℂ {g | scPack B g}

private theorem scGen {ι : Type} [DecidableEq ι] {a : ℕ} {B : Finset ι} {f : scFun ι a}
    (h : scPack B f) : f ∈ scSpan a B := Submodule.subset_span h

private theorem scJoin {ι : Type} [DecidableEq ι] {a : ℕ} {B T : Finset ι} {f g : scFun ι a}
    (hf : scPack B f) (hg : scPack T g) (hd : Disjoint B T) : scPack (B ∪ T) (f*g) := by
  induction hg generalizing B with
  | nil => simpa using hf
  | @block E T g _ hET ih =>
    obtain ⟨hBE,hBT⟩ := Finset.disjoint_union_right.mp hd
    simpa [Finset.union_assoc, mul_assoc] using
      (scPack.block (ih hf hBE) (Finset.disjoint_union_left.mpr ⟨hBT,hET⟩))

private theorem scSpanJoin {ι : Type} [DecidableEq ι] {a : ℕ} {B T : Finset ι} {f g : scFun ι a}
    (hf : f ∈ scSpan a B) (hg : g ∈ scSpan a T) (hd : Disjoint B T) :
    f*g ∈ scSpan a (B ∪ T) := by
  suffices hh : scSpan a B * scSpan a T ≤ scSpan a (B ∪ T) from hh (Submodule.mul_mem_mul hf hg)
  unfold scSpan
  rw [Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,g,hg,rfl⟩
  exact scGen (scJoin hf hg hd)

private theorem scSingle {ι : Type} {a : ℕ} (k : ι) : scJ ({k} : Finset ι) = (1 : scFun ι a) := by
  classical
  funext c
  simp [scJ]

private theorem scPad {ι : Type} [DecidableEq ι] {a : ℕ} {B : Finset ι} {g : scFun ι a}
    (hg : scPack B g) {k : ι} (hk : k ∉ B) : scPack (insert k B) g := by
  have hd : Disjoint B {k} := by simpa using hk
  simpa [scSingle] using scPack.block hg hd

private theorem scBlockGen {ι : Type} [DecidableEq ι] {a : ℕ} (B : Finset ι) :
    scPack B (scJ (a := a) B) := by
  simpa using (scPack.block (scPack.nil (ι := ι) (a := a)) (Finset.empty_disjoint B))

private theorem scMatchBlock {ι : Type} [DecidableEq ι] {a : ℕ} (T : Finset ι) (k : ι)
    (hk : k ∉ T) : scJ T * scM (a := a) k T = scJ T - scJ (insert k T) := by
  classical
  funext c
  change scJ T c * scM k T c = scJ T c - scJ (insert k T) c
  by_cases hi : Set.InjOn c (T : Set ι)
  · by_cases hm : c k ∈ c '' (T : Set ι)
    · have hM : scM k T c = 1 := by
        obtain ⟨t,ht,he⟩ := hm
        unfold scM
        rw [Finset.sum_eq_single t]
        · simp [he]
        · intro j hj hne
          exact if_neg (fun hj' => hne (hi hj ht (hj'.trans he.symm)))
        · exact fun h => (h ht).elim
      simp [hM, scJ, Set.injOn_insert hk, hi, hm]
    · have hM : scM k T c = 0 := Finset.sum_eq_zero fun j hj =>
        if_neg (fun he => hm ⟨j,hj,he⟩)
      simp [hM, scJ, Set.injOn_insert hk, hi, hm]
  · simp [scJ, Set.injOn_insert hk, hi]

private theorem scGenMatch {ι : Type} [DecidableEq ι] {a : ℕ} {B : Finset ι} {f : scFun ι a}
    (hf : scPack B f) (k : ι) (hk : k ∉ B) : f * scM k B ∈ scSpan a (insert k B) := by
  classical
  induction hf with
  | nil =>
    have hz : scM (a := a) k (∅ : Finset ι) = 0 := by ext c; simp [scM]
    simp [hz]
  | @block B T g hg hd ih =>
    have hkB : k ∉ B := fun h => hk (Finset.mem_union_left _ h)
    have hkT : k ∉ T := fun h => hk (Finset.mem_union_right _ h)
    have hd₁ : Disjoint (insert k B) T := Finset.disjoint_left.mpr (by
      intro j hj hjT
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hkT hjT
      · exact Finset.disjoint_left.mp hd hj hjT)
    have hd₂ : Disjoint B (insert k T) := Finset.disjoint_left.mpr (by
      intro j hj hjT
      rcases Finset.mem_insert.mp hjT with rfl | hjT
      · exact hkB hj
      · exact Finset.disjoint_left.mp hd hj hjT)
    have h₁ : (g * scM k B) * scJ T ∈ scSpan a (insert k (B ∪ T)) := by
      simpa only [Finset.insert_union] using
        scSpanJoin (ih hkB) (scGen (scBlockGen T)) hd₁
    have h₂ := scGen (scPad (scPack.block hg hd) hk)
    have h₃ : g * scJ (insert k T) ∈ scSpan a (insert k (B ∪ T)) := by
      simpa only [Finset.union_insert] using scGen (scPack.block hg hd₂)
    have he : scM (a := a) k (B ∪ T) = scM k B + scM k T := by
      funext c
      exact Finset.sum_union hd
    rw [he, mul_add, mul_assoc g (scJ T) (scM k T), scMatchBlock T k hkT, mul_sub]
    rw [show g * scJ T * scM k B = (g * scM k B) * scJ T by ring]
    exact (scSpan a _).add_mem h₁ ((scSpan a _).sub_mem h₂ h₃)

private theorem scSpanMatch {ι : Type} [DecidableEq ι] {a : ℕ} {B : Finset ι} {f : scFun ι a}
    (hf : f ∈ scSpan a B) (k : ι) (hk : k ∉ B) : f * scM k B ∈ scSpan a (insert k B) := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact scGenMatch hg k hk
  | zero => simp
  | add g h _ _ ig ih => rw [add_mul]; exact Submodule.add_mem _ ig ih
  | smul r g _ ig => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ig

private noncomputable def scMono {ι : Type} {a : ℕ} (B : Finset ι) : scFun ι a := by
  classical
  exact fun c => if ∀ i ∈ B, ∀ j ∈ B, c i = c j then 1 else 0

private theorem scMonoSpan {ι : Type} [DecidableEq ι] {a : ℕ} (B : Finset ι) :
    scMono B ∈ scSpan a B := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have h : scMono (a := a) (∅ : Finset ι) = 1 := by funext c; simp [scMono]
    rw [h]; exact scGen scPack.nil
  | @insert k B hk ih =>
    rcases B.eq_empty_or_nonempty with rfl | hB
    · have h : scMono (a := a) ({k} : Finset ι) = scJ {k} := by funext c; simp [scMono,scJ]
      simpa [h] using (scGen (scBlockGen (a := a) ({k} : Finset ι)))
    have he : scMono (insert k B) = (B.card : ℂ)⁻¹ • (scMono (a := a) B * scM k B) := by
      funext c
      let mono (S : Finset ι) := ∀ i ∈ S, ∀ j ∈ S, c i = c j
      change (if mono (insert k B) then (1 : ℂ) else 0) =
        (B.card : ℂ)⁻¹ * ((if mono B then 1 else 0) * scM k B c)
      by_cases h : mono B
      · obtain ⟨t,ht⟩ := hB
        by_cases he : c t = c k
        · have hh (i : ι) (hi : i ∈ insert k B) : c i = c k := by
            rcases Finset.mem_insert.mp hi with rfl | hi
            · rfl
            · exact (h i hi t ht).trans he
          have hm : mono (insert k B) := fun i hi j hj => (hh i hi).trans (hh j hj).symm
          have hM : scM k B c = (B.card : ℂ) := by
            unfold scM
            calc
              _ = ∑ _j ∈ B, (1 : ℂ) := Finset.sum_congr rfl fun j hj =>
                if_pos ((h j hj t ht).trans he)
              _ = _ := by simp
          have hn : (B.card : ℂ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr ⟨t,ht⟩
          simp [h,hm,hM,hn]
        · have hm : ¬ mono (insert k B) :=
            fun hh => he (hh t (Finset.mem_insert_of_mem ht) k (Finset.mem_insert_self ..))
          have hM : scM k B c = 0 := Finset.sum_eq_zero fun j hj =>
            if_neg (fun eq => he ((h t ht j hj).trans eq))
          simp [h,hm,hM]
      · have hm : ¬ mono (insert k B) := fun hh => h fun i hi j hj =>
          hh i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
        simp [h,hm]
    rw [he]
    exact Submodule.smul_mem _ _ (scSpanMatch ih k hk)
```
