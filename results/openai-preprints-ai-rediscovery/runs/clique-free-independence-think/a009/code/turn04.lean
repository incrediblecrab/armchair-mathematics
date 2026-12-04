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

set_option maxHeartbeats 1200000 in
theorem induced_seed_graph_window
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (r k q L : ℕ) (hG : G.CliqueFree r)
    (hseed : ∀ s ∈ W.powersetCard k, ¬ G.IsIndepSet (s : Set V))
    (hcost : ((W.product W).filter (fun p => G.Adj p.1 p.2)).card ≤ L) :
    let H := G.induce (W : Set V)
    H.CliqueFree r ∧ H.indepNum < k ∧
      (((W.card - (k - 1) * q) * q : ℕ) : ℝ) / W.card ≤ averageDegree H ∧
      averageDegree H ≤ (L : ℝ) / W.card := by
  classical
  let H : SimpleGraph ↥W := G.induce (W : Set V)
  let emb : ↥W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hfree : H.CliqueFree r := by
    intro s hs
    refine hG (s.map emb) ⟨?_, by simpa only [Finset.card_map] using hs.2⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact hs.1 ha hb (fun e => hxy (congrArg emb e))
  have small (s : Finset ↥W) (hs : H.IsIndepSet (s : Set ↥W)) : s.card < k := by
    by_contra! hk
    obtain ⟨t, hts, htk⟩ := Finset.le_card_iff_exists_subset_card.mp hk
    have hsub : t.map emb ⊆ W := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
      exact a.property
    apply hseed (t.map emb)
      (Finset.mem_powersetCard.mpr ⟨hsub, by simpa only [Finset.card_map] using htk⟩)
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact hs (hts ha) (hts hb) (fun e => hxy (congrArg emb e))
  have hα : H.indepNum < k := by
    obtain ⟨s, hs⟩ : ∃ s : Finset ↥W, H.IsNIndepSet H.indepNum s :=
      SimpleGraph.exists_isNIndepSet_indepNum
    simpa only [hs.2] using small s hs.1
  let lo := (Finset.univ : Finset ↥W).filter (fun v => H.degree v < q)
  let C : Finset (Finset ↥W) :=
    lo.powerset.filter (fun s : Finset ↥W => H.IsIndepSet (s : Set ↥W))
  have hC : C.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro x hx
    simp at hx
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image C Finset.card hC
  have hIlo : I ⊆ lo := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
  have hIi : H.IsIndepSet (I : Set ↥W) := (Finset.mem_filter.mp hI).2
  have dom : lo ⊆ I.biUnion (fun v => insert v (H.neighborFinset v)) := by
    intro v hv
    by_contra hn
    have hvI : v ∉ I := fun h =>
      hn (Finset.mem_biUnion.mpr ⟨v, h, Finset.mem_insert_self _ _⟩)
    have hna (w : ↥W) (hw : w ∈ I) : ¬ H.Adj w v := by
      intro he
      apply hn
      exact Finset.mem_biUnion.mpr ⟨w, hw,
        Finset.mem_insert.mpr (Or.inr (by simpa using he : v ∈ H.neighborFinset w))⟩
    have hins : H.IsIndepSet ((insert v I : Finset ↥W) : Set ↥W) := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · exact (hxy rfl).elim
        · exact fun he => hna y hy he.symm
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hna x hx
        · exact hIi hx hy hxy
    have hc := hmax (insert v I) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hv, hIlo⟩), hins⟩)
    simpa [hvI] using hc
  have hlo : lo.card ≤ (k - 1) * q := by
    calc
      _ ≤ _ := Finset.card_le_card dom
      _ ≤ ∑ v ∈ I, (insert v (H.neighborFinset v)).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ I, q := by
        apply Finset.sum_le_sum
        intro v hv
        have hd : H.degree v < q := (Finset.mem_filter.mp (hIlo hv)).2
        have hn : v ∉ H.neighborFinset v := by simp
        simpa [hn] using (show H.degree v + 1 ≤ q from hd)
      _ = I.card * q := by simp
      _ ≤ _ := Nat.mul_le_mul_right q (by have := small I hIi; omega)
  let U := (Finset.univ : Finset ↥W) \ lo
  have hUcard : U.card = W.card - lo.card := by
    simp [U, Finset.card_sdiff_of_subset (Finset.subset_univ lo)]
  have hUdeg (v : ↥W) (hv : v ∈ U) : q ≤ H.degree v := by
    have hn : v ∉ lo := (Finset.mem_sdiff.mp hv).2
    simpa [lo] using hn
  have lower : (W.card - (k - 1) * q) * q ≤ 2 * H.edgeFinset.card := by
    calc
      _ ≤ U.card * q := Nat.mul_le_mul_right q (by rw [hUcard]; omega)
      _ = ∑ _v ∈ U, q := by simp
      _ ≤ ∑ v ∈ U, H.degree v := Finset.sum_le_sum hUdeg
      _ ≤ ∑ v : ↥W, H.degree v := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (by intros; exact Nat.zero_le _)
      _ = _ := by first | exact H.sum_degrees_eq_twice_card_edges | exact?
  let F : Finset (V × V) := (W.product W).filter (fun p => G.Adj p.1 p.2)
  let enc (a : H.Dart) : ↥F :=
    ⟨(a.fst.val, a.snd.val), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨a.fst.property, a.snd.property⟩, a.adj⟩⟩
  have he : Function.Injective enc := by
    intro a b hab
    have hp : (a.fst.val, a.snd.val) = (b.fst.val, b.snd.val) := congrArg Subtype.val hab
    have hf : a.fst = b.fst := Subtype.ext (congrArg Prod.fst hp)
    have hs : a.snd = b.snd := Subtype.ext (congrArg Prod.snd hp)
    first
    | exact SimpleGraph.Dart.ext (Prod.ext hf hs)
    | exact SimpleGraph.Dart.ext hf hs
    | cases a
      cases b
      congr 1 <;> first | exact Prod.ext hf hs | exact hf | exact hs
  have upper : 2 * H.edgeFinset.card ≤ L := by
    calc
      _ = Fintype.card H.Dart := by
        symm
        first | exact H.dart_card_eq_twice_card_edges | exact?
      _ ≤ Fintype.card ↥F := Fintype.card_le_of_injective enc he
      _ = F.card := Fintype.card_coe _
      _ ≤ L := hcost
  have havg : averageDegree H = ((2 * H.edgeFinset.card : ℕ) : ℝ) / W.card := by
    simp [averageDegree] <;> congr! <;> exact Subsingleton.elim _ _
  refine ⟨hfree, hα, ?_, ?_⟩
  · rw [havg]
    exact div_le_div_of_nonneg_right (by exact_mod_cast lower) (by positivity)
  · rw [havg]
    exact div_le_div_of_nonneg_right (by exact_mod_cast upper) (by positivity)



end Problem
