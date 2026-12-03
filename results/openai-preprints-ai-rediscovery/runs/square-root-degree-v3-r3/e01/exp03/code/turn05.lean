import Mathlib

open scoped BigOperators

namespace Problem

abbrev Cube (ι : Type*) := ι → Bool

def sign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

noncomputable def character {ι : Type*} (s : Finset ι) (x : Cube ι) : ℝ :=
  ∏ i ∈ s, sign (x i)

noncomputable def fourierCoeff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) : ℝ := by
  classical
  exact average (fun x => f x * character s x)

noncomputable def fourierDegree {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Finset ι => fourierCoeff f s ≠ 0)).sup Finset.card

def IsBoolean {α : Type*} (f : α → ℝ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 1

noncomputable def singletonSum {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℝ :=
  ∑ i, fourierCoeff f {i}

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ C * Real.sqrt (fourierDegree f)


section

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def quint12K (n w k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1),
    (-1 : ℤ)^j * (w.choose j : ℤ) * ((n-w).choose (k-j) : ℤ)

private def quint12Weight : ℕ → ℤ
  | 0 => 21
  | 1 => -6
  | 2 => 1
  | _ => 0

-- Multiplying this radial identity by the character of the distinguished
-- pair gives a certificate supported on Fourier levels 7, 9 and 11.
private theorem quint12_certificate_value : ∀ w : Fin 11,
    32 * (quint12Weight w.val - quint12Weight (10-w.val)) =
      quint12K 10 w.val 5 + 3 * quint12K 10 w.val 7 + 6 * quint12K 10 w.val 9 := by
  decide

private def quint12Band (k : ℕ) (a b c d e g : ℤ) : ℤ :=
  (1-2*a) * quint12K 12 0 k + (12-2*b) * quint12K 12 1 k +
  (66-2*c) * quint12K 12 2 k + (220-2*d) * quint12K 12 3 k +
  (495-2*e) * quint12K 12 4 k + (792-2*g) * quint12K 12 5 k

private theorem quint12_layers (a b c d e g : ℤ)
    (h7 : quint12Band 7 a b c d e g = 0)
    (h9 : quint12Band 9 a b c d e g = 0)
    (h11 : quint12Band 11 a b c d e g = 0) :
    d = 10 + 56*a - 21*b + 6*c ∧
    e = 75 + 189*a - 64*b + 14*c ∧
    g = 246 + 216*a - 70*b + 14*c ∧
    quint12Band 1 a b c d e g = 256 * (15 - 12*a + 4*b - c) := by
  change (1-2*a)*792 + (12-2*b)*(-132) + (66-2*c)*(-48) +
    (220-2*d)*36 + (495-2*e)*8 + (792-2*g)*(-20) = 0 at h7
  change (1-2*a)*220 + (12-2*b)*(-110) + (66-2*c)*40 +
    (220-2*d)*(-2) + (495-2*e)*(-12) + (792-2*g)*10 = 0 at h9
  change (1-2*a)*12 + (12-2*b)*(-10) + (66-2*c)*8 +
    (220-2*d)*(-6) + (495-2*e)*4 + (792-2*g)*(-2) = 0 at h11
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  change (1-2*a)*12 + (12-2*b)*10 + (66-2*c)*8 +
    (220-2*d)*6 + (495-2*e)*4 + (792-2*g)*2 = _
  linarith

theorem quint12_profile_arithmetic (a b c : ℤ)
    (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h3 : 0 ≤ 10 + 56*a - 21*b + 6*c)
    (h4 : 0 ≤ 75 + 189*a - 64*b + 14*c)
    (hL : 18 ≤ 15 - 12*a + 4*b - c) :
    (a = 0 ∧ b = 3 ∧ c = 9) ∨ (a = 0 ∧ b = 4 ∧ c = 13) := by
  have lo : 8 + 16*a ≤ 3*b := by linarith
  have hi : 8*b ≤ 33 + 21*a := by linarith
  have hzero : a = 0 := by omega
  subst a
  have hb : b = 3 ∨ b = 4 := by omega
  rcases hb with rfl | rfl
  · exact Or.inl ⟨rfl, rfl, by omega⟩
  · exact Or.inr ⟨rfl, rfl, by omega⟩

private abbrev quint12Pairs := (Finset.univ : Finset (Fin 12)).powersetCard 2

private theorem quint12_pair_sum (s : Finset (Fin 12)) (v : ℕ) :
    (∑ e ∈ quint12Pairs, if e ∈ s.powersetCard 2 then v else 0) =
      s.card.choose 2 * v := by
  classical
  have hs : s.powersetCard 2 ⊆ quint12Pairs := by
    intro e he
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp he).2⟩
  have hf : quint12Pairs.filter (fun e => e ∈ s.powersetCard 2) =
      s.powersetCard 2 := by
    ext e
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨hs h, h⟩⟩
  rw [← Finset.sum_filter, hf]
  simp [Finset.card_powersetCard]

private def quint12Load (ts qs : Finset (Finset (Fin 12))) (e : Finset (Fin 12)) : ℕ :=
  (∑ q ∈ qs, if e ∈ q.powersetCard 2 then 1 else 0) +
  (∑ t ∈ ts, if e ∈ (tᶜ).powersetCard 2 then 1 else 0)

private theorem quint12_obstruction (ts qs : Finset (Finset (Fin 12)))
    (ht : ∀ t ∈ ts, t.card = 3) (hq : ∀ q ∈ qs, q.card = 4)
    (hn : ts.Nonempty) (hm : ∀ e ∈ quint12Pairs, 5 ∣ quint12Load ts qs e) :
    180 ≤ qs.card * 6 + ts.card * 36 := by
  classical
  obtain ⟨t, htm⟩ := hn
  have hc (a : Finset (Fin 12)) (ha : a ∈ ts) : (aᶜ).card = 9 := by
    simp [Finset.card_compl, ht a ha]
  have lower (e : Finset (Fin 12)) (he : e ∈ quint12Pairs) :
      (if e ∈ (tᶜ).powersetCard 2 then 5 else 0) ≤ quint12Load ts qs e := by
    split_ifs with h
    · have hp := Finset.single_le_sum
          (f := fun a : Finset (Fin 12) => if e ∈ (aᶜ).powersetCard 2 then 1 else (0 : ℕ))
          (fun a _ => Nat.zero_le _) htm
      simp only [if_pos h] at hp
      have hd := hm e he
      unfold quint12Load at hd ⊢
      omega
    · exact Nat.zero_le _
  have count (A : Finset (Finset (Fin 12))) (g : Finset (Fin 12) → Finset (Fin 12))
      (k : ℕ) (hk : ∀ a ∈ A, (g a).card = k) :
      (∑ e ∈ quint12Pairs, ∑ a ∈ A, if e ∈ (g a).powersetCard 2 then 1 else (0 : ℕ)) =
        A.card * k.choose 2 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _a ∈ A, k.choose 2 := Finset.sum_congr rfl
        (fun a ha => by rw [quint12_pair_sum, hk a ha, Nat.mul_one])
      _ = _ := by simp
  have hl := Finset.sum_le_sum lower
  rw [quint12_pair_sum, hc t htm] at hl
  unfold quint12Load at hl
  rw [Finset.sum_add_distrib] at hl
  exact hl.trans (Nat.add_le_add (count qs (fun a => a) 4 hq).le
    (count ts (fun a => aᶜ) 9 hc).le)

-- For an odd truth table, band 1 is 2048 times the singleton sum.
theorem quint12_band_bound (a b c g : ℤ) (ts qs : Finset (Finset (Fin 12)))
    (ha : 0 ≤ a) (ha' : a ≤ 1)
    (ht : ∀ t ∈ ts, t.card = 3) (hq : ∀ q ∈ qs, q.card = 4)
    (h7 : quint12Band 7 a b c ts.card qs.card g = 0)
    (h9 : quint12Band 9 a b c ts.card qs.card g = 0)
    (h11 : quint12Band 11 a b c ts.card qs.card g = 0)
    (hm : ∀ e ∈ quint12Pairs, (quint12Load ts qs e : ℤ) % 5 =
      (b - c + (ts.card : ℤ) - a) % 5) :
    quint12Band 1 a b c ts.card qs.card g ≤ 4352 := by
  obtain ⟨hts, hqs, _, hL⟩ := quint12_layers _ _ _ _ _ _ h7 h9 h11
  rw [hL]
  by_contra! h
  have p := quint12_profile_arithmetic a b c ha ha' (by omega) (by omega) (by omega)
  rcases p with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    have hn : ts.Nonempty := Finset.card_pos.mp (by omega)
    have hd (e : Finset (Fin 12)) (he : e ∈ quint12Pairs) :
        5 ∣ quint12Load ts qs e := by
      have hh := hm e he
      omega
    have hu := quint12_obstruction ts qs ht hq hn hd
    omega

end



end Problem
