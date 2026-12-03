```lean
noncomputable def edgeLoad {I : Type} [Fintype I] (w : Bool → ℝ)
    (f : (I → Bool) → Bool) (x : I → Bool) : ℝ :=
  ∑ i : I, if f (flip x {i}) ≠ f x then w (x i) else 0

theorem edgeLoad_one {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    edgeLoad (fun _ => 1) f x = (sensitivityAt f x : ℝ) := by
  classical
  unfold edgeLoad
  rw [← Finset.sum_filter]
  simp [sensitivityAt]

def wFractionalBound : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (f : (I → Bool) → Bool)
    (u : Bool → ℝ) (L : ℝ) (B : J → I → Bool) (w : J → ℝ),
    (∀ b, 0 < u b) → 1 ≤ L → f (fun _ => false) = false →
    (∀ j, f (B j) = true) → (∀ j, 0 ≤ w j) →
    (∀ i, (∑ j ∈ Finset.univ.filter (fun j => B j i = true), w j) ≤ 1) →
    (∀ x, edgeLoad u f x ≤ L * u (f x)) → (∑ j, w j) ≤ L ^ 2

def wXor {I : Type} (x z : I → Bool) : I → Bool :=
  fun i => Bool.xor (x i) (z i)

def wNorm {I : Type} (f : (I → Bool) → Bool) (x z : I → Bool) : Bool :=
  Bool.xor (f x) (f (wXor x z))

theorem wXor_flip {I : Type} (x z : I → Bool) (B : Finset I) :
    wXor x (flip z B) = flip (wXor x z) B := by
  classical
  funext i
  by_cases hi : i ∈ B <;> cases hx : x i <;> cases hz : z i <;>
    simp [wXor, flip, hi, hx, hz]

theorem wNorm_zero {I : Type} (f : (I → Bool) → Bool) (x : I → Bool) :
    wNorm f x (fun _ => false) = false := by
  have he : wXor x (fun _ => false) = x := by
    funext i
    cases hx : x i <;> simp [wXor, hx]
  simp [wNorm, he]

theorem sensitivityAt_wNorm {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x z : I → Bool) : sensitivityAt (wNorm f x) z = sensitivityAt f (wXor x z) := by
  classical
  have cancel (a b c : Bool) : (Bool.xor a b ≠ Bool.xor a c) ↔ b ≠ c := by
    cases a <;> cases b <;> cases c <;> decide
  unfold sensitivityAt
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  unfold wNorm
  rw [wXor_flip]
  exact cancel _ _ _

theorem wFlip_of_zero {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (h0 : sensitivity f = 0) (x : I → Bool) (B : Finset I) : f (flip x B) = f x := by
  classical
  have hs (y : I → Bool) (i : I) : f (flip y {i}) = f y := by
    by_contra hne
    have hpos : 0 < sensitivityAt f y :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    have hle : sensitivityAt f y ≤ sensitivity f := Finset.le_sup (Finset.mem_univ _)
    omega
  induction B using Finset.induction_on with
  | empty =>
    have he : flip x ∅ = x := by funext i; simp [flip]
    rw [he]
  | @insert i B hi ih =>
    have he : flip x (insert i B) = flip (flip x B) {i} := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [flip, hi]
      · simp [flip, hj]
    rw [he, hs, ih]

theorem wUnit_of_fractionalBound (H : wFractionalBound) {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) : blockSensitivity f ≤ sensitivity f ^ 2 := by
  classical
  apply Finset.sup_le
  intro x _
  apply Finset.sup_le
  intro blocks _
  dsimp only
  split_ifs with hb
  · by_cases hn : blocks.Nonempty
    · obtain ⟨D,hD⟩ := hn
      have hs : 1 ≤ sensitivity f := by
        by_contra! h
        exact (hb.2 D hD).2 (wFlip_of_zero f (by omega) x D)
      let A (p : ↥blocks) (i : I) : Bool := decide (i ∈ p.val)
      have hA (p : ↥blocks) : wNorm f x (A p) = true := by
        have he : wXor x (A p) = flip x p.val := by
          funext i
          by_cases h : i ∈ p.val <;> cases hx : x i <;> simp [wXor, A, flip, h, hx]
        unfold wNorm
        rw [he]
        have hne := (hb.2 _ p.property).2
        revert hne
        cases f x <;> cases f (flip x p.val) <;> decide
      have hcap (i : I) :
          (∑ j ∈ Finset.univ.filter (fun j => A j i = true), (1 : ℝ)) ≤ 1 := by
        let S := Finset.univ.filter (fun j => A j i = true)
        have hc : S.card ≤ 1 := by
          apply Finset.card_le_one.mpr
          intro p hp q hq
          by_contra hne
          have hd := hb.1 p.val p.property q.val q.property (fun e => hne (Subtype.ext e))
          exact Finset.disjoint_left.mp hd (of_decide_eq_true (Finset.mem_filter.mp hp).2)
            (of_decide_eq_true (Finset.mem_filter.mp hq).2)
        change (∑ _j ∈ S, (1 : ℝ)) ≤ 1
        simpa using (show (S.card : ℝ) ≤ 1 by exact_mod_cast hc)
      have hw (z : I → Bool) :
          edgeLoad (fun _ => 1) (wNorm f x) z ≤ (sensitivity f : ℝ) * 1 := by
        rw [edgeLoad_one, sensitivityAt_wNorm, mul_one]
        exact_mod_cast (show sensitivityAt f (wXor x z) ≤ sensitivity f from
          Finset.le_sup (Finset.mem_univ _))
      have hbound := H (wNorm f x) (fun _ => 1) (sensitivity f : ℝ) A (fun _ => 1)
        (fun _ => zero_lt_one) (by exact_mod_cast hs) (wNorm_zero f x) hA
        (fun _ => zero_le_one) hcap hw
      have hreal : (blocks.card : ℝ) ≤ (sensitivity f : ℝ) ^ 2 := by simpa using hbound
      exact_mod_cast hreal
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  · exact Nat.zero_le _

theorem P_of_wFractionalBound (H : wFractionalBound) : P := by
  refine ⟨1, fun n f => ?_⟩
  rw [one_mul]
  exact_mod_cast wUnit_of_fractionalBound H f
```
