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

/-- A truncated obstruction to selecting low-multiplicity centers in a triangle-free
link. Every independent set of size at most `k` is charged either to an occupied
center or to an occupied neighbor, using only sets of size at most `k + 1`.

In particular, with `t = s + 1`, the two error terms in the mean-only
joint-survival lower bound already cover its positive term whenever its
emptiness threshold is at least `s + 1`. Reweighting the centers does not
remove this obstruction. -/
theorem weighted_center_selection_obstruction
    {V : Type} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (A C : Finset V) (hC : C ⊆ A)
    (htri : ∀ u ∈ C, ∀ v ∈ A, ∀ w ∈ A,
      H.Adj u v → H.Adj u w → ¬ H.Adj v w)
    (weight : V → ℕ) (k t : ℕ) :
    let F := A.powerset.filter (fun I => ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y)
    let L := F.filter (fun I => I.card ≤ k)
    let m := fun v : V => (F.filter (fun I => I.card ≤ k + 1 ∧ v ∈ I)).card
    (∑ u ∈ C, weight u) * (t * L.card) ≤
      (t * 2^(t+1)) * (∑ u ∈ C, weight u * m u) +
      2 * ∑ v ∈ A, (∑ u ∈ C.filter (fun u => H.Adj u v), weight u) * m v := by
  classical
  intro F L m
  have hf {I : Finset V} :
      I ∈ F ↔ I ⊆ A ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
  let free (v : V) (I : Finset V) := ∀ w ∈ I, ¬ H.Adj v w
  have free_count (v : V) (hv : v ∈ A) :
      (L.filter (free v)).card ≤ 2 * m v := by
    let O := F.filter (fun I => I.card ≤ k + 1 ∧ v ∈ I)
    have hsub : L.filter (free v) ⊆ O ∪ O.image (fun I => I.erase v) := by
      intro I hi
      obtain ⟨hL, he⟩ := Finset.mem_filter.mp hi
      obtain ⟨hI, hk⟩ := Finset.mem_filter.mp hL
      by_cases h : v ∈ I
      · exact Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨hI, by omega, h⟩))
      · obtain ⟨hA, hind⟩ := hf.mp hI
        have hins : insert v I ∈ F := by
          apply hf.mpr
          constructor
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hv
            · exact hA hz
          · intro x hx y hy
            rcases Finset.mem_insert.mp hx with rfl | hx
            · rcases Finset.mem_insert.mp hy with rfl | hy
              · simp
              · exact he y hy
            · rcases Finset.mem_insert.mp hy with rfl | hy
              · exact fun hxy => he x hx hxy.symm
              · exact hind x hx y hy
        have ho : insert v I ∈ O := by
          apply Finset.mem_filter.mpr
          refine ⟨hins, ?_, by simp⟩
          rw [Finset.card_insert_of_notMem h]
          omega
        exact Finset.mem_union.mpr (Or.inr
          (Finset.mem_image.mpr ⟨insert v I, ho, by simp [h]⟩))
    calc
      _ ≤ (O ∪ O.image (fun I => I.erase v)).card := Finset.card_le_card hsub
      _ ≤ O.card + (O.image (fun I => I.erase v)).card := Finset.card_union_le _ _
      _ ≤ O.card + O.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * m v := by change O.card + O.card = 2 * O.card; omega
  have one_center (u : V) (hu : u ∈ C) :
      t * L.card ≤ (t * 2^(t+1)) * m u +
        2 * ∑ v ∈ A.filter (H.Adj u), m v := by
    let B := A.filter (H.Adj u)
    let T (I : Finset V) := B.filter (fun v => free v I)
    let S := L.filter (fun I => (T I).card ≤ t)
    let R := (L.filter (free u)).filter (fun I => (T I).card ≤ t)
    let tile (J : Finset V) := (T J).powerset.image (fun Q => J ∪ Q)
    have htiles : S ⊆ R.biUnion tile := by
      intro I hi
      obtain ⟨hL, ht⟩ := Finset.mem_filter.mp hi
      obtain ⟨hI, hk⟩ := Finset.mem_filter.mp hL
      obtain ⟨hA, hind⟩ := hf.mp hI
      let J := I \ B
      have hJI : J ⊆ I := fun _ hz => (Finset.mem_sdiff.mp hz).1
      have hJL : J ∈ L := by
        exact Finset.mem_filter.mpr
          ⟨hf.mpr ⟨fun _ hz => hA (hJI hz),
            fun x hx y hy => hind x (hJI hx) y (hJI hy)⟩,
            (Finset.card_le_card hJI).trans hk⟩
      have hjfree : free u J := by
        intro w hw huw
        exact (Finset.mem_sdiff.mp hw).2
          (Finset.mem_filter.mpr ⟨hA (hJI hw), huw⟩)
      -- Erasing neighbors of `u` cannot unblock another neighbor of `u`.
      have heq : T J = T I := by
        ext v
        constructor
        · intro hv
          obtain ⟨hvB, hvJ⟩ := Finset.mem_filter.mp hv
          refine Finset.mem_filter.mpr ⟨hvB, ?_⟩
          intro w hw
          by_cases hwB : w ∈ B
          · obtain ⟨hvA, huv⟩ := Finset.mem_filter.mp hvB
            obtain ⟨hwA, huw⟩ := Finset.mem_filter.mp hwB
            exact htri u hu v hvA w hwA huv huw
          · exact hvJ w (Finset.mem_sdiff.mpr ⟨hw, hwB⟩)
        · intro hv
          obtain ⟨hvB, hvI⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨hvB, fun w hw => hvI w (hJI hw)⟩
      have hJR : J ∈ R := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hJL, hjfree⟩, by simpa only [heq] using ht⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨J, hJR, Finset.mem_image.mpr ⟨I ∩ B, Finset.mem_powerset.mpr ?_, ?_⟩⟩
      · rw [heq]
        intro v hv
        obtain ⟨hvI, hvB⟩ := Finset.mem_inter.mp hv
        exact Finset.mem_filter.mpr ⟨hvB, hind v hvI⟩
      · ext v
        simp [J] <;> tauto
    have hsmall : S.card ≤ 2^(t+1) * m u := by
      calc
        _ ≤ (R.biUnion tile).card := Finset.card_le_card htiles
        _ ≤ ∑ J ∈ R, (tile J).card := by apply Finset.card_biUnion_le
        _ ≤ ∑ _J ∈ R, 2^t := by
          apply Finset.sum_le_sum
          intro J hJ
          calc
            (tile J).card ≤ (T J).powerset.card := Finset.card_image_le
            _ = 2^(T J).card := Finset.card_powerset _
            _ ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2)
              (Finset.mem_filter.mp hJ).2
        _ = 2^t * R.card := by simp [Nat.mul_comm]
        _ ≤ 2^t * (2 * m u) := Nat.mul_le_mul_left _
          ((Finset.card_le_card (Finset.filter_subset _ _)).trans (free_count u (hC hu)))
        _ = _ := by rw [pow_succ]; ac_rfl
    have hmarks :
        (∑ I ∈ L, (T I).card) = ∑ v ∈ B, (L.filter (free v)).card := by
      have card_sum {W : Type} (D : Finset W) : D.card = ∑ _z ∈ D, (1 : ℕ) := by simp
      simp only [T, card_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
    calc
      t * L.card = ∑ _I ∈ L, t := by simp [Nat.mul_comm]
      _ ≤ ∑ I ∈ L, ((if (T I).card ≤ t then t else 0) + (T I).card) := by
        apply Finset.sum_le_sum
        intro I _
        split <;> omega
      _ = t * S.card + ∑ I ∈ L, (T I).card := by
        rw [Finset.sum_add_distrib]
        congr 1
        calc
          _ = ∑ _I ∈ S, t := by simp only [S, Finset.sum_filter]
          _ = _ := by simp [Nat.mul_comm]
      _ ≤ t * (2^(t+1) * m u) + ∑ v ∈ B, 2 * m v := by
        rw [hmarks]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hsmall)
          (Finset.sum_le_sum fun v hv => free_count v (Finset.mem_filter.mp hv).1)
      _ = _ := by rw [← Finset.mul_sum]; simp only [B, Nat.mul_assoc]
  have swap :
      (∑ u ∈ C, weight u * ∑ v ∈ A.filter (H.Adj u), m v) =
        ∑ v ∈ A, (∑ u ∈ C.filter (fun u => H.Adj u v), weight u) * m v := by
    simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul,
      mul_zero, zero_mul]
    rw [Finset.sum_comm]
  calc
    _ = ∑ u ∈ C, weight u * (t * L.card) := by rw [Finset.sum_mul]
    _ ≤ ∑ u ∈ C, weight u * ((t * 2^(t+1)) * m u +
          2 * ∑ v ∈ A.filter (H.Adj u), m v) :=
      Finset.sum_le_sum fun u hu => Nat.mul_le_mul_left _ (one_center u hu)
    _ = ∑ u ∈ C, ((t * 2^(t+1)) * (weight u * m u) +
          2 * (weight u * ∑ v ∈ A.filter (H.Adj u), m v)) := by
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, swap]



end Problem
