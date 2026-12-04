```lean
set_option maxHeartbeats 2000000 in
theorem selberg_harmonic_le_squarefree_totient_mass (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / n) ≤
      ∑ r ∈ (Finset.Icc 1 M).filter Squarefree, (1 : ℝ) / r.totient := by
  classical
  let A (P : Finset ℕ) (x : ℕ) :=
    (Finset.Icc 1 x).filter (fun n => ∀ q : ℕ, q.Prime → q ∣ n → q ∈ P)
  let B (P : Finset ℕ) (x : ℕ) := (A P x).filter Squarefree
  let H (P : Finset ℕ) (x : ℕ) := ∑ n ∈ A P x, (1 : ℝ) / n
  let G (P : Finset ℕ) (x : ℕ) := ∑ n ∈ B P x, (1 : ℝ) / n.totient
  have memA {P : Finset ℕ} {x n : ℕ} :
      n ∈ A P x ↔ 1 ≤ n ∧ n ≤ x ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ∈ P := by
    simp only [A, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  have memB {P : Finset ℕ} {x n : ℕ} :
      n ∈ B P x ↔ n ∈ A P x ∧ Squarefree n := by
    simp only [B, Finset.mem_filter]
  have main : ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → ∀ x, H P x ≤ G P x := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      intro _ x
      have unit {n : ℕ} (hn : n ∈ A ∅ x) : n = 1 := by
        by_contra h
        obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd h
        simpa using (memA.mp hn).2.2 q hq hd
      have he : B ∅ x = A ∅ x := by
        ext n
        exact ⟨fun hn => (memB.mp hn).1,
          fun hn => memB.mpr ⟨hn, by simp [unit hn]⟩⟩
      apply le_of_eq
      change (∑ n ∈ A ∅ x, (1 : ℝ) / n) = ∑ n ∈ B ∅ x, (1 : ℝ) / n.totient
      rw [he]
      exact Finset.sum_congr rfl fun n hn => by simp [unit hn]
    | @insert p P hpP ih =>
      intro hpr X
      have hp := hpr p (Finset.mem_insert_self p P)
      have hpr' : ∀ q ∈ P, Nat.Prime q :=
        fun q hq => hpr q (Finset.mem_insert.mpr (Or.inr hq))
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      have hp0 : (0 : ℝ) < p := by linarith
      have inj : Function.Injective (fun k : ℕ => p * k) :=
        fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
      have free {x n : ℕ} (hn : n ∈ A P x) : ¬ p ∣ n :=
        fun hd => hpP ((memA.mp hn).2.2 p hp hd)
      have cop {x n : ℕ} (hn : n ∈ A P x) : p.Coprime n :=
        hp.coprime_iff_not_dvd.mpr (free hn)
      have up {x n : ℕ} (hn : n ∈ A P x) : n ∈ A (insert p P) x := by
        obtain ⟨hl, hu, ha⟩ := memA.mp hn
        exact memA.mpr ⟨hl, hu, fun q hq hd => Finset.mem_insert.mpr (.inr (ha q hq hd))⟩
      have times {x n : ℕ} (hn : n ∈ A (insert p P) (x / p)) :
          p * n ∈ A (insert p P) x := by
        obtain ⟨hl, hu, ha⟩ := memA.mp hn
        refine memA.mpr ⟨Nat.mul_pos hp.pos hl, ?_, ?_⟩
        · simpa only [Nat.mul_comm n p] using (Nat.le_div_iff_mul_le hp.pos).mp hu
        · intro q hq hd
          rcases hq.dvd_mul.mp hd with hd | hd
          · have e : q = p := ((Nat.dvd_prime hp).mp hd).resolve_left hq.ne_one
            exact Finset.mem_insert.mpr (.inl e)
          · exact ha q hq hd
      have disj {x : ℕ} {s : Finset ℕ} (hs : s ⊆ A P x) (t : Finset ℕ) :
          Disjoint s (t.image (fun k => p * k)) := by
        apply Finset.disjoint_left.mpr
        intro n hn ht
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
        exact free (hs hn) ⟨k, rfl⟩
      have splitA (x : ℕ) :
          A (insert p P) x =
            A P x ∪ (A (insert p P) (x / p)).image (fun k => p * k) := by
        ext n
        rw [Finset.mem_union, Finset.mem_image]
        constructor
        · intro hn
          obtain ⟨hl, hu, ha⟩ := memA.mp hn
          by_cases hd : p ∣ n
          · obtain ⟨k, rfl⟩ := hd
            right
            refine ⟨k, memA.mpr ⟨?_, ?_, ?_⟩, rfl⟩
            · exact Nat.pos_of_ne_zero (fun e => by simp [e] at hl)
            · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa only [Nat.mul_comm p k] using hu)
            · exact fun q hq hqk => ha q hq (dvd_mul_of_dvd_right hqk p)
          · left
            refine memA.mpr ⟨hl, hu, fun q hq hqn => ?_⟩
            exact (Finset.mem_insert.mp (ha q hq hqn)).resolve_left (fun e => hd (e ▸ hqn))
        · rintro (hn | ⟨k, hk, rfl⟩)
          · exact up hn
          · exact times hk
      have recH (x : ℕ) :
          H (insert p P) x = H P x + H (insert p P) (x / p) / p := by
        have hd := disj (x := x) (s := A P x) (by intro n hn; exact hn)
          (A (insert p P) (x / p))
        change (∑ n ∈ A (insert p P) x, (1 : ℝ) / n) = _
        rw [splitA x, Finset.sum_union hd, Finset.sum_image (fun _ _ _ _ e => inj e)]
        simp only [H, Finset.sum_div, div_div, Nat.cast_mul, mul_comm]
      have monoH (x : ℕ) : H (insert p P) (x / p) ≤ H (insert p P) x := by
        unfold H
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          obtain ⟨hl, hu, ha⟩ := memA.mp hn
          exact memA.mpr ⟨hl, hu.trans (Nat.div_le_self _ _), ha⟩
        · intros
          positivity
      have tail (x : ℕ) : H (insert p P) x / p ≤ H P x / ((p : ℝ) - 1) := by
        have he : H (insert p P) x * p =
            H P x * p + H (insert p P) (x / p) := by
          calc
            _ = (H P x + H (insert p P) (x / p) / p) * p :=
              congrArg (fun z : ℝ => z * p) (recH x)
            _ = _ := by rw [add_mul, div_mul_cancel₀ _ hp0.ne']
        apply (div_le_div_iff₀ hp0 (sub_pos.mpr hp1)).mpr
        linarith only [he, monoH x]
      have subB (x : ℕ) :
          B P x ∪ (B P (x / p)).image (fun k => p * k) ⊆ B (insert p P) x := by
        intro n hn
        rcases Finset.mem_union.mp hn with hn | hn
        · exact memB.mpr ⟨up (memB.mp hn).1, (memB.mp hn).2⟩
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
          obtain ⟨ha, hsk⟩ := memB.mp hk
          refine memB.mpr ⟨times (up ha), ?_⟩
          have hc := cop ha
          have hsp : Squarefree p := hp.squarefree
          first
          | exact (Nat.squarefree_mul hc).mpr ⟨hsp, hsk⟩
          | exact Nat.squarefree_mul.mpr ⟨hc, hsp, hsk⟩
          | exact (squarefree_mul hc.isRelPrime).mpr ⟨hsp, hsk⟩
          | exact squarefree_mul.mpr ⟨hc.isRelPrime, hsp, hsk⟩
          | exact?
      have tot {x n : ℕ} (hn : n ∈ B P x) :
          ((p * n).totient : ℝ) = (n.totient : ℝ) * ((p : ℝ) - 1) := by
        have hc := cop (memB.mp hn).1
        have hφ : p.totient = p - 1 := by
          first | exact Nat.totient_prime hp | exact hp.totient | exact?
        rw [Nat.totient_mul hc, hφ, Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_one, mul_comm]
      have recG (x : ℕ) : G P x + G P (x / p) / ((p : ℝ) - 1) ≤ G (insert p P) x := by
        have hd := disj (x := x) (s := B P x) (by intro n hn; exact (memB.mp hn).1)
          (B P (x / p))
        calc
          _ = ∑ n ∈ B P x ∪ (B P (x / p)).image (fun k => p * k),
              (1 : ℝ) / n.totient := by
            rw [Finset.sum_union hd, Finset.sum_image (fun _ _ _ _ e => inj e)]
            unfold G
            rw [Finset.sum_div]
            apply congrArg (_ + ·)
            exact Finset.sum_congr rfl fun n hn => by rw [div_div, tot hn]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subB x) (by intros; positivity)
      calc
        H (insert p P) X = H P X + H (insert p P) (X / p) / p := recH X
        _ ≤ G P X + G P (X / p) / ((p : ℝ) - 1) :=
          add_le_add (ih hpr' X) ((tail _).trans
            (div_le_div_of_nonneg_right (ih hpr' _) (sub_nonneg.mpr hp1.le)))
        _ ≤ G (insert p P) X := recG X
  let P := (Finset.Icc 1 M).filter Nat.Prime
  have hP : ∀ q ∈ P, Nat.Prime q := fun _ hq => (Finset.mem_filter.mp hq).2
  have he : A P M = Finset.Icc 1 M := by
    ext n
    constructor
    · intro hn
      exact (Finset.mem_filter.mp hn).1
    · intro hn
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
      exact memA.mpr ⟨hl, hu, fun q hq hd => Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hq.pos, (Nat.le_of_dvd hl hd).trans hu⟩, hq⟩⟩
  simpa only [H, G, B, he] using main P hP M
```
