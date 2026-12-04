import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


-- from e01/library/l00
theorem independent_certificates_le_sensitivityAt
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (J : Finset (Finset I)) (cert : Finset I → Finset I)
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hc : ∀ B ∈ J, ∀ y : I → Bool,
      (∀ i ∈ cert B, y i = flip x B i) → f y ≠ f x)
    (hind : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint (cert A) B) :
    ∃ y : I → Bool, f y = f x ∧ J.card ≤ sensitivityAt f y := by
  classical
  let U := J.biUnion id
  let Z := U.powerset.filter fun S => f (flip x S) = f x
  have hflip0 : flip x ∅ = x := by
    funext i
    simp [flip]
  have hZ : (∅ : Finset I) ∈ Z :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by rw [hflip0]⟩
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨∅, hZ⟩
  have hs : S ⊆ U ∧ f (flip x S) = f x := by simpa [Z] using hSZ
  have hmiss (B : {B // B ∈ J}) : ∃ i, i ∈ B.val ∧ i ∉ S := by
    by_contra! h
    apply hc B.val B.property (flip x S) ?_ hs.2
    intro i hi
    by_cases hib : i ∈ B.val
    · simp [flip, hib, h i hib]
    · have his : i ∉ S := by
        intro his
        have hiU : i ∈ J.biUnion id := hs.1 his
        obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hiU
        have hne : B.val ≠ A := by
          intro he
          exact hib (he.symm ▸ hiA)
        exact Finset.disjoint_left.mp (hind B.val B.property A hA hne) hi hiA
      simp [flip, hib, his]
  choose g hg hn using hmiss
  have hsing (i : I) (hiU : i ∈ U) (his : i ∉ S) :
      f (flip (flip x S) {i}) ≠ f (flip x S) := by
    have hiZ : insert i S ∉ Z := by
      intro hm
      have hle := hmax (insert i S) hm
      simp [his] at hle
    have hne : f (flip x (insert i S)) ≠ f x := by
      intro he
      exact hiZ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiU hs.1), he⟩)
    have hflip : flip (flip x S) {i} = flip x (insert i S) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [flip, his]
      · simp [flip, hk]
    rwa [hflip, hs.2]
  let D : Finset I :=
    Finset.univ.filter fun i => f (flip (flip x S) {i}) ≠ f (flip x S)
  let F : ↥J → ↥D :=
    fun B => ⟨g B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hsing _ (Finset.mem_biUnion.mpr ⟨B.val, B.property, hg B⟩) (hn B)⟩⟩
  have hF : Function.Injective F := by
    intro A B hab
    have he : g A = g B := congrArg Subtype.val hab
    by_contra hAB
    have hne : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
    exact Finset.disjoint_left.mp (hd A.val A.property B.val B.property hne)
      (hg A) (he.symm ▸ hg B)
  refine ⟨flip x S, hs.2, ?_⟩
  change J.card ≤ D.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

namespace TrianglePacking

/-- A pairwise-intersecting family of blocks of size at most two, each
meeting the covered coordinates exactly once, has a common coordinate. -/
theorem one_covered_star {I : Type} (U : Finset I) (K : Finset (Finset I))
    (hne : K.Nonempty) (hsize : ∀ A ∈ K, A.card ≤ 2)
    (hone : ∀ A ∈ K, (A ∩ U).card = 1)
    (hmeet : ∀ A ∈ K, ∀ B ∈ K, ∃ x ∈ A, x ∈ B) :
    ∃ x : I, ∀ A ∈ K, x ∈ A := by
  classical
  have uniqueHit (A : Finset I) (hA : A ∈ K) :
      ∃ a ∈ A, a ∈ U ∧ ∀ x ∈ A, x ∈ U → x = a := by
    obtain ⟨a, he⟩ := Finset.card_eq_one.mp (hone A hA)
    have ha : a ∈ A ∩ U := he ▸ Finset.mem_singleton_self _
    obtain ⟨haA, haU⟩ := Finset.mem_inter.mp ha
    refine ⟨a, haA, haU, fun x hx hu => ?_⟩
    exact Finset.mem_singleton.mp (he ▸ Finset.mem_inter.mpr ⟨hx, hu⟩)
  have exactPair {A : Finset I} (hA : A ∈ K) {a c : I}
      (hac : a ≠ c) (ha : a ∈ A) (hc : c ∈ A) : A = {a, c} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ha
      · simpa only [Finset.mem_singleton.mp hi] using hc
    · simpa [hac] using hsize A hA
  obtain ⟨A, hA⟩ := hne
  obtain ⟨a, haA, haU, huniqA⟩ := uniqueHit A hA
  by_cases hall : ∀ B ∈ K, a ∈ B
  · exact ⟨a, hall⟩
  push_neg at hall
  obtain ⟨B, hB, hab⟩ := hall
  obtain ⟨b, hbB, hbU, _⟩ := uniqueHit B hB
  obtain ⟨c, hcA, hcB⟩ := hmeet A hA B hB
  have hca : c ≠ a := fun e => hab (e ▸ hcB)
  have hcU : c ∉ U := fun hu => hca (huniqA c hcA hu)
  have hpairA := exactPair hA hca.symm haA hcA
  have hpairB := exactPair hB (fun e => hcU (e ▸ hbU)) hbB hcB
  refine ⟨c, fun C hC => ?_⟩
  by_contra hcC
  have forced {D : Finset I} {z : I} (hD : D ∈ K) (hp : D = {z, c}) : z ∈ C := by
    obtain ⟨i, hi, hiC⟩ := hmeet D hD C hC
    rw [hp] at hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hiC
    · exact False.elim (hcC (Finset.mem_singleton.mp hi ▸ hiC))
  obtain ⟨z, _, _, hu⟩ := uniqueHit C hC
  have haz := hu a (forced hA hpairA) haU
  have hbz := hu b (forced hB hpairB) hbU
  exact hab ((haz.trans hbz.symm).symm ▸ hbB)

def Separated {I : Type} (M : Finset (Finset I)) : Prop :=
  ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B

private theorem sep_insert {I : Type} {M : Finset (Finset I)} {E : Finset I}
    (hs : Separated M) (hd : ∀ F ∈ M, Disjoint E F) : Separated (insert E M) := by
  classical
  intro A hA B hB hn
  rcases Finset.mem_insert.mp hA with rfl | hA
  · rcases Finset.mem_insert.mp hB with rfl | hB
    · exact False.elim (hn rfl)
    · exact hd B hB
  · rcases Finset.mem_insert.mp hB with rfl | hB
    · exact (hd A hA).symm
    · exact hs A hA B hB hn

/-- Two blocks that would each meet only the same member of a maximum
disjoint packing cannot replace that member by two disjoint blocks. -/
theorem no_double_exchange {I : Type} {J M : Finset (Finset I)}
    (hsub : M ⊆ J) (hsep : Separated M)
    (hmax : ∀ T ⊆ J, Separated T → T.card ≤ M.card)
    {E A B : Finset I} (hE : E ∈ M) (hA : A ∈ J) (hB : B ∈ J)
    (hna : A.Nonempty) (hnb : B.Nonempty)
    (ha : ∀ F ∈ M, F ≠ E → Disjoint A F)
    (hb : ∀ F ∈ M, F ≠ E → Disjoint B F) :
    ∃ x ∈ A, x ∈ B := by
  classical
  by_contra! hnone
  have hd : Disjoint A B := Finset.disjoint_left.mpr hnone
  have da (F : Finset I) (hF : F ∈ M.erase E) : Disjoint A F :=
    ha F (Finset.mem_erase.mp hF).2 (Finset.mem_erase.mp hF).1
  have db (F : Finset I) (hF : F ∈ M.erase E) : Disjoint B F :=
    hb F (Finset.mem_erase.mp hF).2 (Finset.mem_erase.mp hF).1
  obtain ⟨a, haA⟩ := hna
  obtain ⟨b, hbB⟩ := hnb
  have na : A ∉ M.erase E := fun h =>
    Finset.disjoint_left.mp (da A h) haA haA
  have nb : B ∉ M.erase E := fun h =>
    Finset.disjoint_left.mp (db B h) hbB hbB
  have nab : A ≠ B := fun h => Finset.disjoint_left.mp hd haA (h ▸ haA)
  have se : Separated (M.erase E) := fun X hX Y hY =>
    hsep X (Finset.mem_of_mem_erase hX) Y (Finset.mem_of_mem_erase hY)
  have hab : ∀ F ∈ insert B (M.erase E), Disjoint A F := by
    intro F hF
    rcases Finset.mem_insert.mp hF with rfl | hF
    · exact hd
    · exact da F hF
  have sub : insert A (insert B (M.erase E)) ⊆ J :=
    Finset.insert_subset hA (Finset.insert_subset hB
      (fun X hX => hsub (Finset.mem_of_mem_erase hX)))
  have bad := hmax _ sub (sep_insert (sep_insert se db) hab)
  have ninsert : A ∉ insert B (M.erase E) := by simp [nab, na]
  simp only [Finset.card_insert_of_notMem ninsert, Finset.card_insert_of_notMem nb,
    Finset.card_erase_of_mem hE] at bad
  omega

end TrianglePacking



end Problem
