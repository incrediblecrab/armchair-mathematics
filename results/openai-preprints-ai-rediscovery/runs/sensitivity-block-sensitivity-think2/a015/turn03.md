```lean
namespace GuardedFacePacking

open scoped BigOperators

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

private theorem extract_rows (S : Finset J) (c : J → J → ℕ) (K : ℕ)
    (diag : ∀ i ∈ S, 0 < c i i) (sym : ∀ i j, c i j = c j i)
    (budget : ∀ T ⊆ S, (∑ i ∈ T, ∑ j ∈ T, c i j) ≤ ∑ _i ∈ T, K) :
    ∃ A ⊆ S, S.card ≤ K * A.card ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → c i j = 0 := by
  suffices aux : ∀ n : ℕ, ∀ T : Finset J, T ⊆ S → T.card = n →
      ∃ A ⊆ T, T.card ≤ K * A.card ∧
        ∀ i ∈ A, ∀ j ∈ A, i ≠ j → c i j = 0 from
    aux _ S Finset.Subset.rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hTS hsize
    by_cases he : T = ∅
    · subst T
      exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr he
    obtain ⟨i, hi, low⟩ : ∃ i ∈ T, (∑ j ∈ T, c i j) ≤ K := by
      by_contra! h
      exact (budget T hTS).not_gt (Finset.sum_lt_sum
        (fun j hj => (h j hj).le) ⟨v, hv, h v hv⟩)
    let D := T.filter fun j => 0 < c i j
    have memD (j : J) : j ∈ D ↔ j ∈ T ∧ 0 < c i j := by simp [D]
    have hDT : D ⊆ T := fun j hj => ((memD j).mp hj).1
    have hiD : i ∈ D := (memD i).mpr ⟨hi, diag i (hTS hi)⟩
    have cost : D.card ≤ K := calc
      D.card = ∑ _j ∈ D, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ D, c i j := Finset.sum_le_sum fun j hj => ((memD j).mp hj).2
      _ ≤ ∑ j ∈ T, c i j :=
        Finset.sum_le_sum_of_subset_of_nonneg hDT (by intros; exact Nat.zero_le _)
      _ ≤ K := low
    have rem := Finset.card_sdiff_of_subset hDT
    have leT := Finset.card_le_card hDT
    have dp := Finset.card_pos.mpr (show D.Nonempty from ⟨i, hiD⟩)
    obtain ⟨A, hA, sz, good⟩ := ih (T \ D).card (by omega) (T \ D)
      (fun j hj => hTS (Finset.mem_sdiff.mp hj).1) rfl
    have hiA : i ∉ A := fun h => (Finset.mem_sdiff.mp (hA h)).2 hiD
    have untouched (j : J) (hj : j ∈ A) : c i j = 0 := by
      obtain ⟨ht, hd⟩ := Finset.mem_sdiff.mp (hA hj)
      by_contra ne
      exact hd ((memD j).mpr ⟨ht, Nat.pos_of_ne_zero ne⟩)
    refine ⟨insert i A, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      · exact (Finset.mem_sdiff.mp (hA hj)).1
    · have eqn : (insert i A).card = A.card + 1 := by simp [hiA]
      rw [eqn, Nat.mul_add, Nat.mul_one]
      omega
    · intro j hj k hk ne
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact untouched k ((Finset.mem_insert.mp hk).resolve_left ne.symm)
      · rcases Finset.mem_insert.mp hk with rfl | hk
        · rw [sym]; exact untouched j hj
        · exact good j hj k hk ne

private theorem load_sum (U : Finset I) (T : Finset J) (B : J → Finset I) (d : ℕ)
    (load : ∀ k, (T.filter fun j => k ∈ B j).card ≤ d) :
    (∑ j ∈ T, (U ∩ B j).card) ≤ U.card * d := by
  have hits (V : Finset I) :
      (U ∩ V).card = ∑ k ∈ U, if k ∈ V then (1 : ℕ) else 0 := by
    have e : U.filter (fun k => k ∈ V) = U ∩ V := by ext k; simp
    calc
      _ = ∑ _k ∈ U.filter (fun k => k ∈ V), (1 : ℕ) := by simp [e]
      _ = _ := by rw [Finset.sum_filter]
  calc
    _ = ∑ k ∈ U, ∑ j ∈ T, if k ∈ B j then (1 : ℕ) else 0 := by
      simp_rw [hits]
      exact Finset.sum_comm
    _ = ∑ k ∈ U, (T.filter fun j => k ∈ B j).card := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ _k ∈ U, d := Finset.sum_le_sum fun k _ => load k
    _ = _ := by simp

/-- Only squares based at an accepting point must close. There is no
restriction on how many accepting repairs a rejecting addition can have. -/
theorem upper_face (F : Finset I → Bool)
    (square : ∀ (X : Finset I) (i j : I), i ≠ j → i ∉ X → j ∉ X →
      F X = true → F (insert i X) = true → F (insert j X) = true →
      F (insert i (insert j X)) = true)
    (B G : Finset I) (hb : F B = true)
    (step : ∀ k, k ∉ B → k ∉ G → F (insert k B) = true)
    (Z : Finset I) (sub : B ⊆ Z) (free : Disjoint G Z) : F Z = true := by
  have lift (E : Finset I) : (∀ k ∈ E, k ∉ B ∧ k ∉ G) →
      F (B ∪ E) = true ∧
      ∀ k, k ∉ B ∪ E → k ∉ G → F (insert k (B ∪ E)) = true := by
    induction E using Finset.induction_on with
    | empty => simpa using (fun _ : ∀ k ∈ (∅ : Finset I), k ∉ B ∧ k ∉ G =>
        And.intro hb step)
    | @insert i E hi ih =>
      intro ok
      obtain ⟨old, extend⟩ := ih fun k hk => ok k (Finset.mem_insert_of_mem hk)
      obtain ⟨ib, ig⟩ := ok i (Finset.mem_insert_self _ _)
      have iu : i ∉ B ∪ E := by simp [ib, hi]
      have e : B ∪ insert i E = insert i (B ∪ E) := by ext k; simp; tauto
      rw [e]
      refine ⟨extend i iu ig, ?_⟩
      intro k hk kg
      have ki : k ≠ i := fun h => hk (h ▸ Finset.mem_insert_self _ _)
      have ku : k ∉ B ∪ E := fun h => hk (Finset.mem_insert_of_mem h)
      exact square _ k i ki ku iu old (extend k ku kg) (extend i iu ig)
  have ex := (lift (Z \ B) (fun k hk =>
    ⟨(Finset.mem_sdiff.mp hk).2,
     fun hg => Finset.disjoint_left.mp free hg (Finset.mem_sdiff.mp hk).1⟩)).1
  have e : B ∪ (Z \ B) = Z := by
    ext k
    by_cases h : k ∈ B
    · simp [h, sub h]
    · simp [h]
  simpa only [e] using ex

/-- A packing may use repeated or overlapping rows, with at most `d`
occurrences per coordinate. Row `i` accepts on the entire upper face
requiring `B i` and forbidding `G i`. Its price is `|B i| + 2|G i|`.
The normalized packing mass is at most the maximum price times the
rejecting addition sensitivity. -/
theorem guarded_packing [Fintype I] (F : Finset I → Bool) (S : Finset J)
    (B G : J → Finset I) (a K d : ℕ) (zero : F ∅ = false)
    (adds : ∀ Z, F Z = false →
      (Finset.univ.filter fun k => k ∉ Z ∧ F (insert k Z) = true).card ≤ a)
    (non : ∀ i ∈ S, (B i).Nonempty)
    (free : ∀ i ∈ S, Disjoint (G i) (B i))
    (cert : ∀ i ∈ S, ∀ Z, B i ⊆ Z → Disjoint (G i) Z → F Z = true)
    (price : ∀ i ∈ S, (B i).card + 2 * (G i).card ≤ K)
    (load : ∀ k, (S.filter fun i => k ∈ B i).card ≤ d) :
    S.card ≤ (K * d) * a := by
  classical
  let c (i j : J) := (B i ∩ B j).card + (G i ∩ B j).card + (G j ∩ B i).card
  have diag (i : J) (hi : i ∈ S) : 0 < c i i := by
    have p := Finset.card_pos.mpr (non i hi)
    simp only [c, Finset.inter_self]
    omega
  have sym (i j : J) : c i j = c j i := by
    dsimp [c]
    rw [Finset.inter_comm (B i) (B j)]
    omega
  have budget (T : Finset J) (ts : T ⊆ S) :
      (∑ i ∈ T, ∑ j ∈ T, c i j) ≤ ∑ _i ∈ T, K * d := by
    have ld (k : I) : (T.filter fun i => k ∈ B i).card ≤ d := by
      refine (Finset.card_le_card ?_).trans (load k)
      intro i hi
      exact Finset.mem_filter.mpr ⟨ts (Finset.mem_filter.mp hi).1,
        (Finset.mem_filter.mp hi).2⟩
    have swap : (∑ i ∈ T, ∑ j ∈ T, (G j ∩ B i).card) =
        ∑ i ∈ T, ∑ j ∈ T, (G i ∩ B j).card := Finset.sum_comm
    calc
      _ = ∑ i ∈ T, ((∑ j ∈ T, (B i ∩ B j).card) +
          (∑ j ∈ T, (G i ∩ B j).card) + (∑ j ∈ T, (G i ∩ B j).card)) := by
        simp only [c, Finset.sum_add_distrib, swap]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have h₁ := load_sum (B i) T B d ld
        have h₂ := load_sum (G i) T B d ld
        have h₃ := Nat.mul_le_mul_right d (price i (ts hi))
        nlinarith only [h₁, h₂, h₃]
  obtain ⟨A, hAS, size, good⟩ := extract_rows S c (K*d) diag sym budget
  let U := A.biUnion B
  let Q := U.powerset.filter fun Z => F Z = false
  have memQ (Z : Finset I) : Z ∈ Q ↔ Z ⊆ U ∧ F Z = false := by simp [Q]
  have qne : Q.Nonempty := ⟨∅, (memQ _).mpr ⟨Finset.empty_subset _, zero⟩⟩
  obtain ⟨Z, hz, maximal⟩ := Finset.exists_max_image Q Finset.card qne
  obtain ⟨zu, reject⟩ := (memQ Z).mp hz
  have sensitive (k : I) (ku : k ∈ U) (kz : k ∉ Z) : F (insert k Z) = true := by
    cases h : F (insert k Z) with
    | true => rfl
    | false =>
      have incl : insert k Z ⊆ U := by
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl
        · exact ku
        · exact zu hl
      have bad := maximal _ ((memQ _).mpr ⟨incl, h⟩)
      simp [kz] at bad
  have missing (i : J) (hi : i ∈ A) : ∃ k ∈ B i, k ∉ Z := by
    have clean : Disjoint (G i) U := by
      apply Finset.disjoint_left.mpr
      intro k kg ku
      obtain ⟨j, hj, kb⟩ := Finset.mem_biUnion.mp ku
      by_cases eqn : i = j
      · subst j; exact Finset.disjoint_left.mp (free i (hAS hi)) kg kb
      · have z := good i hi j hj eqn
        have p := Finset.card_pos.mpr
          (show (G i ∩ B j).Nonempty from ⟨k, Finset.mem_inter.mpr ⟨kg, kb⟩⟩)
        dsimp [c] at z
        omega
    by_contra! h
    have accept := cert i (hAS hi) Z h (clean.mono_right zu)
    simp [reject] at accept
  choose pick bp outside using missing
  let V := Finset.univ.filter fun k => k ∉ Z ∧ F (insert k Z) = true
  let inj (i : ↥A) : ↥V :=
    ⟨pick i i.property, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      outside i i.property, sensitive _ (Finset.mem_biUnion.mpr
        ⟨i.val, i.property, bp i i.property⟩) (outside i i.property)⟩⟩
  have one : Function.Injective inj := by
    intro i j e
    apply Subtype.ext
    by_contra ne
    have same : pick i i.property = pick j j.property :=
      congrArg Subtype.val e
    have p := Finset.card_pos.mpr (show (B i ∩ B j).Nonempty from
      ⟨pick i i.property, Finset.mem_inter.mpr ⟨bp i i.property, same ▸ bp j j.property⟩⟩)
    have z := good i i.property j j.property ne
    dsimp [c] at z
    omega
  have count : A.card ≤ V.card := by
    simpa using Fintype.card_le_of_injective inj one
  exact size.trans (Nat.mul_le_mul_left _ (count.trans (adds Z reject)))

end GuardedFacePacking
```
