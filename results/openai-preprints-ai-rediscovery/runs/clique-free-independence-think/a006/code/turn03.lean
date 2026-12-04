import Mathlib

namespace Problem

noncomputable def averageDegree {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)

def P : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree r → 2 ≤ averageDegree G →
        c * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
          (G.indepNum : ℝ)

-- library carried over from clique-free-independence-v3-r1

-- from e01/library/l00
namespace Problem

theorem overlay_choose_product (a b k l : ℕ) :
    a.choose k * b.choose l ≤ (a + b).choose (k + l) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum
    (f := fun ij : ℕ × ℕ => a.choose ij.1 * b.choose ij.2)
    (fun _ _ => Nat.zero_le _)
    (show (k, l) ∈ Finset.HasAntidiagonal.antidiagonal (k + l) by simp)

end Problem

-- from e01/library/l01
namespace Problem

theorem wheel6_choose_tiles (m : ℕ) :
    (Nat.choose 120 39)^m ≤ (120*m).choose (39*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [pow_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (overlay_choose_product _ _ _ _)

end Problem

-- from e01/library/l02
namespace Problem

set_option maxRecDepth 16384 in
theorem wheel6_exponential_certificate (m : ℕ) (hm : m ≠ 0) :
    3^m * (3025 : ℕ)^(40*m) <
      2^m * 24^(78*m) * (120*m).choose (39*m) := by
  have ht : 3 * (3025 : ℕ)^40 < 2 * 24^78 * Nat.choose 120 39 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 39 ≤ 120)]
    decide
  calc
    _ = (3 * (3025 : ℕ)^40)^m := by simp only [mul_pow, pow_mul]
    _ < (2 * 24^78 * Nat.choose 120 39)^m :=
      (Nat.pow_lt_pow_iff_left hm).mpr ht
    _ = 2^m * 24^(78*m) * (Nat.choose 120 39)^m := by
      simp only [mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (wheel6_choose_tiles m)

end Problem

-- from e01/library/l03
namespace Problem

theorem overlay_coeff_bound (p : Polynomial ℕ) (s t : ℕ) :
    p.coeff s * t^s ≤ p.eval t := by
  by_cases hs : s ∈ p.support
  · rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact Finset.single_le_sum (f := fun j => p.coeff j * t^j)
      (fun _ _ => Nat.zero_le _) hs
  · have hz : p.coeff s = 0 := by
      simpa only [Polynomial.mem_support_iff, not_not] using hs
    simp [hz]

end Problem

-- from e01/library/l04
namespace Problem

noncomputable def wheel6Q : Polynomial ℕ :=
  1 + Polynomial.C 6 * Polynomial.X + Polynomial.C 5 * Polynomial.X^2

theorem wheel6_first_moment_numerator (m : ℕ) (hm : m ≠ 0) :
    3^m * ((wheel6Q^(20*m)).coeff (39*m))^2 <
      2^m * (120*m).choose (39*m) := by
  have hv : wheel6Q.eval 24 = 3025 := by norm_num [wheel6Q]
  have hc := overlay_coeff_bound (wheel6Q^(20*m)) (39*m) 24
  rw [Polynomial.eval_pow, hv] at hc
  have hs := pow_le_pow_left' hc 2
  rw [mul_pow, ← pow_mul, ← pow_mul,
    show 39*m*2 = 78*m by omega, show 20*m*2 = 40*m by omega] at hs
  have h := (Nat.mul_le_mul_left (3^m) hs).trans_lt
    (wheel6_exponential_certificate m hm)
  by_contra! hbad
  have hrev := Nat.mul_le_mul_right (24^(78*m)) hbad
  exact (not_lt_of_ge hrev)
    (by simpa only [mul_assoc, mul_comm, mul_left_comm] using h)

end Problem

-- from e01/library/l05
namespace Problem

theorem wheel6_first_moment_rate (m : ℕ) (hm : m ≠ 0) :
    (((wheel6Q^(20*m)).coeff (39*m) : ℚ)^2) /
      ((120*m).choose (39*m) : ℚ) < (2/3 : ℚ)^m := by
  have hn : 0 < (120*m).choose (39*m) := Nat.choose_pos (by omega)
  have hden : (0 : ℚ) < ((120*m).choose (39*m) : ℚ) := by exact_mod_cast hn
  have h3 : 0 < (3 : ℚ)^m := by positivity
  rw [div_pow, div_lt_div_iff₀ hden h3, mul_comm _ ((3 : ℚ)^m)]
  exact_mod_cast wheel6_first_moment_numerator m hm

end Problem

-- from e02/library/l00
theorem thinning_equalized_edge {L : Type*} [DecidableEq L]
    (U V : Finset L) (k : ℕ) (hU : U.card ≤ k) (hV : V.card ≤ k) {q : ℝ}
    (hq : 0 < q) :
    q^(U ∪ V).card * q^(k-U.card) * q^(k-V.card) =
      (q^k)^2 / q^(U ∩ V).card := by
  rw [eq_div_iff (pow_pos hq _).ne', ← pow_add, ← pow_add, ← pow_add, ← pow_mul]
  congr 1
  have := Finset.card_union_add_card_inter U V
  omega

-- from e03/library/l00
private theorem thinning_peel {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (L : ℕ) (W : Finset V) :
    ∃ U ⊆ W, (∀ v ∈ U, L < (F.filter (fun C => C ⊆ U ∧ v ∈ C)).card) ∧
      (F.filter (fun C => C ⊆ W ∧ ¬ C ⊆ U)).card ≤ L * (W.card - U.card) := by
  classical
  by_cases h : ∀ v ∈ W, L < (F.filter (fun C => C ⊆ W ∧ v ∈ C)).card
  · exact ⟨W, fun _ hx => hx, h, by simp⟩
  push_neg at h
  obtain ⟨v, hv, hcost⟩ := h
  obtain ⟨U, hUR, hgood, hpaid⟩ := thinning_peel F L (W.erase v)
  refine ⟨U, fun _ hx => (Finset.mem_erase.mp (hUR hx)).2, hgood, ?_⟩
  have hsub : (F.filter (fun C => C ⊆ W ∧ ¬ C ⊆ U)) ⊆
      (F.filter (fun C => C ⊆ W.erase v ∧ ¬ C ⊆ U)) ∪
      (F.filter (fun C => C ⊆ W ∧ v ∈ C)) := by
    intro C hC
    obtain ⟨hCF, hCW, hCU⟩ := Finset.mem_filter.mp hC
    by_cases hvc : v ∈ C
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hCF, hCW, hvc⟩))
    · apply Finset.mem_union.mpr
      refine Or.inl (Finset.mem_filter.mpr ⟨hCF, ?_, hCU⟩)
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun e => hvc (e ▸ hx), hCW hx⟩
  have hpos : 0 < W.card := Finset.card_pos.mpr ⟨v, hv⟩
  have hu := Finset.card_le_card hUR
  have he := Finset.card_erase_of_mem hv
  have hd : W.card - U.card = ((W.erase v).card - U.card) + 1 := by omega
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add hpaid hcost
    _ = _ := by rw [hd, Nat.mul_succ]
termination_by W.card
decreasing_by
  change (W.erase v).card < W.card
  have hpos : 0 < W.card := Finset.card_pos.mpr ⟨v, hv⟩
  have he := Finset.card_erase_of_mem hv
  omega

theorem thinning_large_core {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (W : Finset V) (L m : ℕ)
    (hn : ∀ C ∈ F, C.Nonempty)
    (hsmall : ∀ A ⊆ W, (F.filter (fun C => C ⊆ A)).card ≤ L * A.card →
      A.card ≤ m) :
    ∃ U ⊆ W, (W \ U).card ≤ m ∧
      ∀ v ∈ U, L < (F.filter (fun C => C ⊆ U ∧ v ∈ C)).card := by
  classical
  obtain ⟨U, hUW, hrich, hlost⟩ := thinning_peel F L W
  refine ⟨U, hUW, hsmall (W \ U) (fun _ hx => (Finset.mem_sdiff.mp hx).1) ?_, hrich⟩
  rw [Finset.card_sdiff_of_subset hUW]
  apply le_trans (Finset.card_le_card ?_) hlost
  intro C hC
  obtain ⟨hCF, hsub⟩ := Finset.mem_filter.mp hC
  obtain ⟨v, hv⟩ := hn C hCF
  exact Finset.mem_filter.mpr ⟨hCF, fun _ hx => (Finset.mem_sdiff.mp (hsub hx)).1,
    fun h => (Finset.mem_sdiff.mp (hsub hv)).2 (h hv)⟩

private theorem overlay_move_tile {V : Type} [Fintype V] [DecidableEq V]
    (S T : Finset V) (h : S.card = T.card) :
    ∃ e : Equiv.Perm V, S.map e.toEmbedding = T := by
  classical
  let a : {x // x ∈ S} ≃ {x // x ∈ T} :=
    Fintype.equivOfCardEq (by simpa using h)
  let b : {x // x ∉ S} ≃ {x // x ∉ T} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_subtype_compl, Fintype.card_coe, h])
  let u := Equiv.sumCompl (fun x : V => x ∈ S)
  let v := Equiv.sumCompl (fun x : V => x ∈ T)
  let e : Equiv.Perm V := u.symm.trans ((a.sumCongr b).trans v)
  have left (x : {x // x ∈ S}) : e x.val = (a x).val := by
    calc
      _ = e (u (Sum.inl x)) := rfl
      _ = v ((a.sumCongr b) (Sum.inl x)) := by simp [e]
      _ = _ := rfl
  refine ⟨e, Finset.eq_of_subset_of_card_le ?_ (by simpa using h.ge)⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  change e x ∈ T
  rw [left ⟨x, hx⟩]
  exact (a ⟨x, hx⟩).property

theorem overlay_shuffle_moment {V : Type} [Fintype V] [DecidableEq V]
    (A B : Finset (Finset V)) (k : ℕ)
    (hA : ∀ I ∈ A, I.card = k) (hB : ∀ T ∈ B, T.card = k) :
    (Fintype.card V).choose k *
        (∑ π : Equiv.Perm V, (A.filter (fun I => I.map π.toEmbedding ∈ B)).card) =
      Fintype.card (Equiv.Perm V) * A.card * B.card := by
  classical
  let fiber (I T : Finset V) :=
    Finset.univ.filter (fun π : Equiv.Perm V => I.map π.toEmbedding = T)
  have transport (I S T : Finset V) (hst : S.card = T.card) :
      (fiber I S).card ≤ (fiber I T).card := by
    obtain ⟨e, he⟩ := overlay_move_tile S T hst
    let b : Equiv.Perm V ↪ Equiv.Perm V :=
      ⟨fun π => π.trans e, by
        intro π ρ h
        ext x
        apply e.injective
        exact congrArg (fun τ : Equiv.Perm V => τ x) h⟩
    calc
      _ = ((fiber I S).map b).card := by simp
      _ ≤ _ := by
        apply Finset.card_le_card
        intro ρ hρ
        obtain ⟨π, hπ, rfl⟩ := Finset.mem_map.mp hρ
        have hh : I.map π.toEmbedding = S := (Finset.mem_filter.mp hπ).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        change I.map (π.trans e).toEmbedding = T
        calc
          _ = (I.map π.toEmbedding).map e.toEmbedding := by
            rw [Finset.map_map] <;> rfl
          _ = T := by rw [hh, he]
  have card_sum {W : Type} (D : Finset W) : D.card = ∑ _x ∈ D, (1 : ℕ) := by simp
  have hits (D : Finset (Finset V)) (I : Finset V) :
      (∑ T ∈ D, (fiber I T).card) =
        ∑ π : Equiv.Perm V, if I.map π.toEmbedding ∈ D then (1 : ℕ) else 0 := by
    simp only [fiber, card_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro π _
    simp
  let K := (Finset.univ : Finset V).powersetCard k
  have hK : K.card = (Fintype.card V).choose k := by simp [K]
  have single (I T : Finset V) (hi : I.card = k) (ht : T.card = k) :
      (Fintype.card V).choose k * (fiber I T).card = Fintype.card (Equiv.Perm V) := by
    calc
      _ = ∑ _S ∈ K, (fiber I T).card := by simp [hK]
      _ = ∑ S ∈ K, (fiber I S).card := by
        apply Finset.sum_congr rfl
        intro S hS
        have hs : S.card = k := (Finset.mem_powersetCard.mp hS).2
        exact Nat.le_antisymm (transport I T S (ht.trans hs.symm))
          (transport I S T (hs.trans ht.symm))
      _ = _ := by
        rw [hits]
        have hall (π : Equiv.Perm V) : I.map π.toEmbedding ∈ K :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simpa using hi⟩
        simp [hall]
  calc
    _ = (Fintype.card V).choose k *
        (∑ I ∈ A, ∑ π : Equiv.Perm V, if I.map π.toEmbedding ∈ B then (1 : ℕ) else 0) := by
      congr 1
      simp only [card_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = ∑ I ∈ A, ∑ T ∈ B, (Fintype.card V).choose k * (fiber I T).card := by
      simp only [← hits, Finset.mul_sum]
    _ = ∑ _I ∈ A, ∑ _T ∈ B, Fintype.card (Equiv.Perm V) := by
      apply Finset.sum_congr rfl
      intro I hi
      apply Finset.sum_congr rfl
      intro T ht
      exact single I T (hA I hi) (hB T ht)
    _ = _ := by simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]

/-- For two gadget layers, take `A,B` to be their independent `k`-sets and
`X,Y` their within-gadget pairs (`j = 2`). The same permutation eliminates
all common independent `k`-sets and leaves at most `L` shared pairs.
No independence assumption between these two events is needed. -/
theorem overlay_shuffle_with_repair_budget {V : Type} [Fintype V] [DecidableEq V]
    (A B X Y : Finset (Finset V)) (k j L : ℕ)
    (hA : ∀ I ∈ A, I.card = k) (hB : ∀ I ∈ B, I.card = k)
    (hX : ∀ I ∈ X, I.card = j) (hY : ∀ I ∈ Y, I.card = j)
    (hbudget :
      (L+1) * (Fintype.card V).choose j * (A.card * B.card) +
          (Fintype.card V).choose k * (X.card * Y.card) <
        (L+1) * (Fintype.card V).choose j * (Fintype.card V).choose k) :
    ∃ π : Equiv.Perm V,
      (A.filter (fun I => I.map π.toEmbedding ∈ B)).card = 0 ∧
      (X.filter (fun I => I.map π.toEmbedding ∈ Y)).card ≤ L := by
  classical
  let bad (π : Equiv.Perm V) := (A.filter (fun I => I.map π.toEmbedding ∈ B)).card
  let coll (π : Equiv.Perm V) := (X.filter (fun I => I.map π.toEmbedding ∈ Y)).card
  let s := (Fintype.card V).choose k
  let t := (Fintype.card V).choose j
  let N := Fintype.card (Equiv.Perm V)
  have hb : s * (∑ π, bad π) = N * A.card * B.card :=
    overlay_shuffle_moment A B k hA hB
  have hc : t * (∑ π, coll π) = N * X.card * Y.card :=
    overlay_shuffle_moment X Y j hX hY
  by_contra hno
  have each (π : Equiv.Perm V) : L+1 ≤ (L+1) * bad π + coll π := by
    by_cases hz : bad π = 0
    · have hn : ¬ coll π ≤ L := fun hh => hno ⟨π, hz, hh⟩
      simp only [hz, Nat.mul_zero, Nat.zero_add]
      omega
    · calc
        L+1 = (L+1)*1 := by simp
        _ ≤ (L+1)*bad π := Nat.mul_le_mul_left _ (by omega)
        _ ≤ _ := by omega
  have lower : N * (L+1) ≤ (L+1) * (∑ π, bad π) + (∑ π, coll π) := by
    calc
      _ = ∑ _π : Equiv.Perm V, (L+1) := by simp [N]
      _ ≤ ∑ π : Equiv.Perm V, ((L+1) * bad π + coll π) :=
        Finset.sum_le_sum fun π _ => each π
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  have eq : (s*t) * ((L+1) * (∑ π, bad π) + (∑ π, coll π)) =
      N * ((L+1)*t*(A.card*B.card) + s*(X.card*Y.card)) := by
    calc
      _ = (L+1)*t*(s * ∑ π, bad π) + s*(t * ∑ π, coll π) := by ring
      _ = _ := by rw [hb, hc]; ring
  have hlo := Nat.mul_le_mul_left (s*t) lower
  rw [eq] at hlo
  have hpos : 0 < N := Fintype.card_pos
  apply (not_lt_of_ge hlo)
  calc
    _ < N * ((L+1)*t*s) := Nat.mul_lt_mul_of_pos_left hbudget hpos
    _ = _ := by ring



end Problem
