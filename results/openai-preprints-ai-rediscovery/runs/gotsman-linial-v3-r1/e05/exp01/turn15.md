```lean
def scHitBound : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | 0, _+1 => 1
  | _+1, 0 => 0
  | m+1, r+1 => scHitBound m r + scHitBound m (r+2)

noncomputable def scAtoms : List ℝ → ℝ → ℕ
  | [], t => if t = 0 then 1 else 0
  | a :: l, t => scAtoms l t + scAtoms l (t-a)

noncomputable def scWeight : (l : List ℝ) → Cube l.length → ℝ
  | [], _ => 0
  | a :: l, x => (if x 0 then a else 0) + scWeight l (fun i => x i.succ)

theorem scAtoms_count (l : List ℝ) (t : ℝ) :
    scAtoms l t = ∑ x : Cube l.length, if scWeight l x = t then (1 : ℕ) else 0 := by
  classical
  induction l generalizing t with
  | nil => by_cases h : t = 0 <;> simp_all [scWeight, scAtoms, eq_comm]
  | cons a l ih =>
    let F : Cube (l.length+1) → ℕ := fun x => if scWeight (a::l) x = t then 1 else 0
    change scAtoms l t + scAtoms l (t-a) = ∑ x, F x
    apply Eq.trans ?_ ((blockSplitCube l.length).sum_comp F)
    rw [ih t, ih (t-a), Fintype.sum_prod_type, Fintype.sum_bool]
    have h (z : ℝ) : a + z = t ↔ z = t-a := by constructor <;> intro hz <;> linarith
    simp only [F, blockSplitCube, Equiv.coe_fn_mk, scWeight, Fin.cons_zero,
      Fin.cons_succ, Bool.false_eq_true, ite_false, ite_true, zero_add, h]
    exact Nat.add_comm _ _

theorem scAffineTargetBound (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) (T : Finset ℝ) :
    ∑ t ∈ T, scAtoms l t ≤ scHitBound l.length T.card := by
  classical
  induction l generalizing T with
  | nil =>
    by_cases h : T.Nonempty
    · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr h)
      simp [scAtoms, hk, scHitBound, Finset.sum_ite_eq']
      split_ifs <;> decide
    · simp [Finset.not_nonempty_iff_eq_empty.mp h, scHitBound]
  | cons a l ih =>
    by_cases h : T.Nonempty
    · have ha : 0 < a := hl a (by simp)
      have hl' : ∀ b ∈ l, 0 < b := fun b hb => hl b (by simp [hb])
      let p := T.max' h
      have hp : p ∈ T := Finset.max'_mem _ _
      let e : ℝ ↪ ℝ := ⟨fun t => t-a, fun _ _ he => sub_left_inj.mp he⟩
      let U := T.map e
      have hpu : p ∉ U := by
        intro hh
        obtain ⟨t,ht,he⟩ := Finset.mem_map.mp hh
        change t-a = p at he
        have hle : t ≤ p := Finset.le_max' _ _ ht
        linarith
      have heq : ∑ t ∈ T, scAtoms l (t-a) = ∑ t ∈ U, scAtoms l t := by
        unfold U
        rw [Finset.sum_map]
        rfl
      let k := (T.erase p).card
      have hk : T.card = k+1 := (Finset.card_erase_add_one hp).symm
      have hcard : (insert p U).card = k+2 := by simp [hpu, U, hk, Nat.add_assoc]
      have hleft := ih hl' (T.erase p)
      have hright := ih hl' (insert p U)
      change _ ≤ scHitBound l.length k at hleft
      rw [hcard] at hright
      have hm := Finset.sum_erase_add (s := T) (fun t => scAtoms l t) hp
      simp only [scAtoms, Finset.sum_add_distrib, List.length_cons, hk, scHitBound, heq]
      rw [Finset.sum_insert hpu] at hright
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp h, scHitBound]

theorem scConditionedTargetBound (extra l : List ℝ) (hl : ∀ a ∈ l, 0 < a)
    (T : Finset ℝ) :
    ∑ t ∈ T, scAtoms (extra ++ l) t ≤
      2^extra.length * scHitBound l.length T.card := by
  classical
  induction extra generalizing T with
  | nil => simpa using scAffineTargetBound l hl T
  | cons a xs ih =>
    let e : ℝ ↪ ℝ := ⟨fun t => t-a, fun _ _ h => sub_left_inj.mp h⟩
    have h := ih (T.map e)
    simp only [Finset.sum_map, Finset.card_map] at h
    simp only [List.cons_append, scAtoms, Finset.sum_add_distrib, List.length_cons, pow_succ]
    calc
      _ ≤ _ := add_le_add (ih T) h
      _ = _ := by ring

theorem scEightSelectors (extra l : List ℝ) (hl : ∀ a ∈ l, 0 < a)
    (hm : l.length = 8) (T : Finset ℝ) (ht : T.card = 2) :
    (∑ x : Cube (extra ++ l).length,
      if scWeight (extra ++ l) x ∈ T then (1 : ℕ) else 0) ≤ 2^extra.length * 126 := by
  classical
  have ha := scConditionedTargetBound extra l hl T
  rw [hm, ht, show scHitBound 8 2 = 126 by decide] at ha
  simp_rw [scAtoms_count] at ha
  rw [Finset.sum_comm] at ha
  simpa only [Finset.sum_ite_eq, Pi.one_apply] using ha

theorem scNineAffineProfile (m : ℕ) (hm : m ≤ 9) :
    193 * m * 2^m ≤ 9 * 256 * (2^m - scHitBound m 1) := by
  interval_cases m <;> decide

theorem scNineIndependentImpossible {Y : Type*} [Fintype Y]
    (m : Y → ℕ) (w : Y → ℝ) (H : ℝ) (hH : 0 < H)
    (hm : ∀ y, m y ≤ 9)
    (hnz : ∀ y, ((2^(m y) - scHitBound (m y) 1 : ℕ) : ℝ) ≤
      (2 : ℝ)^(m y) * w y)
    (hder : 9*H ≤ ∑ y, (m y : ℝ)) (hsparse : ∑ y, w y ≤ (3/4)*H) : False := by
  have hp (y : Y) : 193 * (m y : ℝ) ≤ (9*256) * w y := by
    have h : (193 : ℝ) * (m y : ℝ) * (2 : ℝ)^(m y) ≤
        (9*256 : ℝ) * ((2^(m y) - scHitBound (m y) 1 : ℕ) : ℝ) := by
      exact_mod_cast scNineAffineProfile (m y) (hm y)
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (2 : ℝ)^(m y))).mp
    linarith only [h, hnz y]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hp y)
  simp only [← Finset.mul_sum] at h
  linarith only [h, hder, hsparse, hH]
```
