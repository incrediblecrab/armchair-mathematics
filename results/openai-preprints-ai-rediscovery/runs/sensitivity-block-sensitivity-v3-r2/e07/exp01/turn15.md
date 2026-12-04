```lean
namespace TrianglePacking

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
  push Not at hall
  obtain ⟨B, hB, hab⟩ := hall
  obtain ⟨b, hbB, hbU, _⟩ := uniqueHit B hB
  obtain ⟨c, hcA, hcB⟩ := hmeet A hA B hB
  have hca : c ≠ a := fun e => hab (e ▸ hcB)
  have hcU : c ∉ U := fun hu => hca (huniqA c hcA hu)
  have hbc : b ≠ c := by rintro rfl; exact hcU hbU
  have hpairA := exactPair hA hca.symm haA hcA
  have hpairB := exactPair hB hbc hbB hcB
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
  by_cases ha : A = E
  · have hb : B ≠ E := fun h => hn (ha.trans h.symm)
    rw [ha]
    exact hd B ((Finset.mem_insert.mp hB).resolve_left hb)
  · have am := (Finset.mem_insert.mp hA).resolve_left ha
    by_cases hb : B = E
    · rw [hb]
      exact (hd A am).symm
    · exact hs A am B ((Finset.mem_insert.mp hB).resolve_left hb) hn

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

/-- Twice the packing mass is at most three times the capacity times the
    size of a matching. This also handles singleton blocks. -/
theorem rank_two_rounding {I : Type} (J : Finset (Finset I))
    (w : Finset I → ℕ) (d : ℕ)
    (hsz : ∀ A ∈ J, A.Nonempty ∧ A.card ≤ 2)
    (hload : ∀ i : I, (∑ A ∈ J, if i ∈ A then w A else 0) ≤ d) :
    ∃ M ⊆ J, Separated M ∧ 2 * (∑ A ∈ J, w A) ≤ 3 * M.card * d := by
  classical
  let Z := J.powerset.filter Separated
  have emptySep : Separated (∅ : Finset (Finset I)) := by simp [Separated]
  have hz : (∅ : Finset (Finset I)) ∈ Z := by simp [Z, emptySep]
  obtain ⟨M, hM, hm⟩ := Z.exists_max_image Finset.card ⟨_, hz⟩
  have sub : M ⊆ J := Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1
  have sep : Separated M := (Finset.mem_filter.mp hM).2
  have mx (T : Finset (Finset I)) (ht : T ⊆ J) (hs : Separated T) : T.card ≤ M.card :=
    hm T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht, hs⟩)
  refine ⟨M, sub, sep, ?_⟩
  let U := M.biUnion id
  have inside {E : Finset I} (he : E ∈ M) : E ⊆ U :=
    fun i hi => Finset.mem_biUnion.mpr ⟨E, he, hi⟩
  have covered (A : Finset I) (ha : A ∈ J) : ∃ E ∈ M, ∃ i ∈ A, i ∈ E := by
    by_contra! hn
    have dd (E : Finset I) (he : E ∈ M) : Disjoint A E :=
      Finset.disjoint_left.mpr (hn E he)
    obtain ⟨i, hi⟩ := (hsz A ha).1
    have na : A ∉ M := fun ham => hn A ham i hi hi
    have bad := mx _ (Finset.insert_subset ha sub) (sep_insert sep dd)
    simp [na] at bad
  let K (E : Finset I) := J.filter fun A => ∃ c ∈ E, A ∩ U = {c}
  have groupBound (E : Finset I) (he : E ∈ M) :
      (∑ A ∈ J, if A ∈ K E then w A else 0) ≤ d := by
    by_cases hn : (K E).Nonempty
    · have orig {A : Finset I} (ha : A ∈ K E) : A ∈ J := (Finset.mem_filter.mp ha).1
      have one (A : Finset I) (ha : A ∈ K E) : (A ∩ U).card = 1 := by
        obtain ⟨c, _, hc⟩ := (Finset.mem_filter.mp ha).2
        simp [hc]
      have avoid (A : Finset I) (ha : A ∈ K E) (F : Finset I) (hf : F ∈ M) (hne : F ≠ E) :
          Disjoint A F := by
        obtain ⟨c, hc, hsing⟩ := (Finset.mem_filter.mp ha).2
        apply Finset.disjoint_left.mpr
        intro i hiA hiF
        have hmem : i ∈ A ∩ U := Finset.mem_inter.mpr ⟨hiA, inside hf hiF⟩
        have hic : i = c := Finset.mem_singleton.mp (hsing ▸ hmem)
        exact Finset.disjoint_left.mp (sep F hf E he hne) hiF (hic ▸ hc)
      have meet (A : Finset I) (ha : A ∈ K E) (B : Finset I) (hb : B ∈ K E) :=
        no_double_exchange sub sep mx he (orig ha) (orig hb)
          (hsz A (orig ha)).1 (hsz B (orig hb)).1 (avoid A ha) (avoid B hb)
      obtain ⟨c, hcommon⟩ := one_covered_star U (K E) hn
        (fun A ha => (hsz A (orig ha)).2) one meet
      apply le_trans _ (hload c)
      apply Finset.sum_le_sum
      intro A _
      by_cases ha : A ∈ K E
      · simp [ha, hcommon A ha]
      · simp [ha]
    · have hh (A : Finset I) : A ∉ K E := fun ha => hn ⟨A, ha⟩
      simp [hh]
  have count (A : Finset I) :
      (∑ i ∈ U, if i ∈ A then w A else 0) = (A ∩ U).card * w A := by
    have hf : (U.filter fun i => i ∈ A) = A ∩ U := by ext i; simp [and_comm]
    rw [← Finset.sum_filter, hf]
    simp
  have lower (A : Finset I) (ha : A ∈ J) :
      2 * w A ≤ (∑ i ∈ U, if i ∈ A then w A else 0) +
        ∑ E ∈ M, if A ∈ K E then w A else 0 := by
    rw [count]
    obtain ⟨E, he, i, hi, hiE⟩ := covered A ha
    have hiU : i ∈ A ∩ U := Finset.mem_inter.mpr ⟨hi, inside he hiE⟩
    have pos := Finset.card_pos.mpr (show (A ∩ U).Nonempty from ⟨_, hiU⟩)
    by_cases h : (A ∩ U).card = 1
    · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h
      have hic : i = c := Finset.mem_singleton.mp (hc ▸ hiU)
      have hak : A ∈ K E := Finset.mem_filter.mpr ⟨ha, c, hic ▸ hiE, hc⟩
      have hs := Finset.single_le_sum (s := M) (f := fun F => if A ∈ K F then w A else 0)
        (fun _ _ => Nat.zero_le _) he
      simp only [if_pos hak] at hs
      simp only [h, one_mul, two_mul]
      exact Nat.add_le_add_left hs _
    · have two : 2 ≤ (A ∩ U).card := by omega
      exact (Nat.mul_le_mul_right (w A) two).trans (Nat.le_add_right _ _)
  have uc : U.card ≤ M.card * 2 := calc
    U.card ≤ ∑ E ∈ M, E.card := Finset.card_biUnion_le
    _ ≤ ∑ _E ∈ M, 2 := Finset.sum_le_sum (fun E he => (hsz E (sub he)).2)
    _ = _ := by simp
  calc
    2 * (∑ A ∈ J, w A) = ∑ A ∈ J, 2 * w A := Finset.mul_sum ..
    _ ≤ ∑ A ∈ J, ((∑ i ∈ U, if i ∈ A then w A else 0) +
          ∑ E ∈ M, if A ∈ K E then w A else 0) := Finset.sum_le_sum lower
    _ = (∑ i ∈ U, ∑ A ∈ J, if i ∈ A then w A else 0) +
          ∑ E ∈ M, ∑ A ∈ J, if A ∈ K E then w A else 0 := by
      rw [Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
    _ ≤ (∑ _i ∈ U, d) + ∑ _E ∈ M, d :=
      Nat.add_le_add (Finset.sum_le_sum fun i _ => hload i) (Finset.sum_le_sum groupBound)
    _ = U.card * d + M.card * d := by simp
    _ ≤ (M.card * 2) * d + M.card * d := Nat.add_le_add_right (Nat.mul_le_mul_right d uc) _
    _ = 3 * M.card * d := by ring

end TrianglePacking
```
