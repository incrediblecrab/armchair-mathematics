```lean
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
```
