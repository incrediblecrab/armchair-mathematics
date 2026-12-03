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

theorem thinning_select_features {V ι : Type*} [DecidableEq V]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset ι) (W : Finset V) (T : ι → Finset V) (a : ι → ℝ)
    (hT : ∀ i ∈ I, T i ⊆ W) :
    ∃ S ⊆ W, (∑ i ∈ I, a i * p ^ (T i).card) ≤
      ∑ i ∈ I, if T i ⊆ S then a i else 0 := by
  classical
  induction W using Finset.induction_on generalizing T a with
  | empty =>
    refine ⟨∅, fun _ h => h, le_of_eq (Finset.sum_congr rfl ?_)⟩
    intro i hi
    have he : T i = ∅ := le_antisymm (hT i hi) (Finset.empty_subset _)
    simp [he]
  | @insert x W hxW ih =>
    let w : ι → ℝ := fun i => if x ∈ T i then p * a i else a i
    have ht : ∀ i ∈ I, (T i).erase x ⊆ W := by
      intro i hi y hy
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hy
      exact (Finset.mem_insert.mp (hT i hi hmem)).resolve_left hne
    obtain ⟨S, hS, hval⟩ := ih (fun i => (T i).erase x) w ht
    have hleft : (∑ i ∈ I, a i * p ^ (T i).card) =
        ∑ i ∈ I, w i * p ^ ((T i).erase x).card := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : x ∈ T i
      · have hc : ((T i).erase x).card + 1 = (T i).card :=
          Finset.card_erase_add_one h
        rw [← hc, pow_succ]
        simp only [w, if_pos h]
        ring
      · simp [w, h]
    let A (U : Finset V) : ℝ := ∑ i ∈ I, if T i ⊆ U then a i else 0
    have hright : (∑ i ∈ I, if (T i).erase x ⊆ S then w i else 0) =
        (1 - p) * A S + p * A (insert x S) := by
      simp only [A, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hins : T i ⊆ insert x S ↔ (T i).erase x ⊆ S := by
        constructor
        · intro h y hy
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hy
          exact (Finset.mem_insert.mp (h hmem)).resolve_left hne
        · intro h y hy
          by_cases e : y = x
          · simp [e]
          · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨e, hy⟩))
      by_cases h : x ∈ T i
      · have hn : ¬ T i ⊆ S := fun hs => hxW (hS (hs h))
        by_cases b : (T i).erase x ⊆ S <;> simp [w, h, hn, hins, b]
      · by_cases b : T i ⊆ S <;> simp [w, h, hins, b] <;> ring
    have hm : (∑ i ∈ I, a i * p ^ (T i).card) ≤
        (1 - p) * A S + p * A (insert x S) :=
      hleft.le.trans (hval.trans hright.le)
    by_cases h : A S ≤ A (insert x S)
    · have hb : (1 - p) * A S + p * A (insert x S) ≤ A (insert x S) := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr h)]
      refine ⟨insert x S, ?_, hm.trans hb⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with e | hy
      · simp [e]
      · exact Finset.mem_insert_of_mem (hS hy)
    · have h' : A (insert x S) ≤ A S := le_of_lt (lt_of_not_ge h)
      have hb : (1 - p) * A S + p * A (insert x S) ≤ A S := by
        nlinarith only [mul_nonneg hp0 (sub_nonneg.mpr h')]
      exact ⟨S, fun _ hy => Finset.mem_insert_of_mem (hS hy), hm.trans hb⟩

theorem thinning_graph_sample {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V)
    (F : Finset (Finset V)) (t : ℕ) (p b : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hF : ∀ X ∈ F, X ⊆ W ∧ X.card = t) :
    ∃ S ⊆ W,
      p * W.card - b * p^2 * (∑ v ∈ W, ((W.filter (G.Adj v)).card : ℝ)) -
        p^t * F.card ≤
      (S.card : ℝ) - b * (∑ v ∈ S, ((S.filter (G.Adj v)).card : ℝ)) -
        (F.filter (· ⊆ S)).card := by
  classical
  let edges (R : Finset V) := (R.product R).filter fun e => G.Adj e.1 e.2
  have hedge (R : Finset V) :
      ((edges R).card : ℝ) = ∑ v ∈ R, ((R.filter (G.Adj v)).card : ℝ) := by
    exact_mod_cast (show (edges R).card = ∑ v ∈ R, (R.filter (G.Adj v)).card by
      simp only [edges, Finset.card_filter]
      exact Finset.sum_product R R (fun e => if G.Adj e.1 e.2 then 1 else 0))
  let T : (V ⊕ ((V × V) ⊕ Finset V)) → Finset V :=
    Sum.elim (fun v => {v}) (Sum.elim (fun e => {e.1, e.2}) id)
  let a : (V ⊕ ((V × V) ⊕ Finset V)) → ℝ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun _ => -b) (fun _ => -1))
  have emem {e : V × V} (he : e ∈ edges W) :
      (e.1 ∈ W ∧ e.2 ∈ W) ∧ G.Adj e.1 e.2 := by
    simpa [edges] using he
  obtain ⟨S, hSW, h⟩ := thinning_select_features p hp0 hp1
      (W.disjSum ((edges W).disjSum F)) W T a (by
    intro i hi
    rcases i with v | (e | X)
    · exact Finset.singleton_subset_iff.mpr (by simpa using hi)
    · have h' := emem (e := e) (by simpa using hi)
      simpa [T, Finset.insert_subset_iff] using h'.1
    · exact (hF X (by simpa using hi)).1)
  have hom {ι : Type} (B : Finset ι) (f : ι → Finset V) (k : ℕ) (w : ℝ)
      (hc : ∀ x ∈ B, (f x).card = k) :
      (∑ x ∈ B, w * p ^ (f x).card) = (B.card : ℝ) * (w * p^k) := by
    calc
      _ = ∑ _x ∈ B, w * p^k :=
        Finset.sum_congr rfl fun x hx => by rw [hc x hx]
      _ = _ := by simp [nsmul_eq_mul]
  have cnt {ι : Type} (B : Finset ι) (q : ι → Prop) [DecidablePred q] (w : ℝ) :
      (∑ x ∈ B, if q x then w else 0) = ((B.filter q).card : ℝ) * w := by
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  have hv : W.filter (fun v => ({v} : Finset V) ⊆ S) = S := by
    ext v
    simp only [Finset.mem_filter, Finset.singleton_subset_iff]
    exact ⟨And.right, fun hv => ⟨hSW hv, hv⟩⟩
  have he : (edges W).filter (fun e => ({e.1,e.2} : Finset V) ⊆ S) = edges S := by
    ext e
    simp only [edges, Finset.mem_filter, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    aesop
  simp only [Finset.sum_disjSum] at h
  change
    (∑ v ∈ W, (1 : ℝ) * p ^ ({v} : Finset V).card) +
        ((∑ e ∈ edges W, (-b) * p ^ ({e.1,e.2} : Finset V).card) +
          ∑ X ∈ F, (-1 : ℝ) * p ^ X.card) ≤
      (∑ v ∈ W, if ({v} : Finset V) ⊆ S then (1 : ℝ) else 0) +
        ((∑ e ∈ edges W, if ({e.1,e.2} : Finset V) ⊆ S then -b else 0) +
          ∑ X ∈ F, if X ⊆ S then (-1 : ℝ) else 0) at h
  have hfSum : (∑ X ∈ F, (-1 : ℝ) * p ^ X.card) =
      (F.card : ℝ) * (-1 * p^t) :=
    hom F (fun X => X) t (-1) (fun X hX => (hF X hX).2)
  rw [hom (edges W) (fun e => {e.1,e.2}) 2 (-b)
      (fun e he => by simp [(emem he).2.ne]), hfSum,
    cnt W (fun v => ({v} : Finset V) ⊆ S) 1, hv,
    cnt (edges W) (fun e => ({e.1,e.2} : Finset V) ⊆ S) (-b), he,
    cnt F (fun X => X ⊆ S) (-1), hedge W, hedge S] at h
  simp only [Finset.card_singleton, pow_one, one_mul, Finset.sum_const,
    nsmul_eq_mul] at h
  exact ⟨S, hSW, by linarith only [h]⟩

theorem thinning_prune {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (b : ℝ) (hb : 0 ≤ b) :
    ∃ R ⊆ S,
      (S.card : ℝ) - b * (∑ v ∈ S, ((S.filter (G.Adj v)).card : ℝ)) ≤ R.card ∧
      ∀ v ∈ R, b * ((R.filter (G.Adj v)).card : ℝ) ≤ 1 := by
  classical
  let d (v : V) : ℝ := (S.filter (G.Adj v)).card
  let R := S.filter fun v => b * d v ≤ 1
  have hRS : R ⊆ S := Finset.filter_subset _ _
  have hR : (R.card : ℝ) = ∑ v ∈ S, if b * d v ≤ 1 then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [R]
  have hsum : (∑ _v ∈ S, (1 : ℝ)) ≤
      ∑ v ∈ S, ((if b * d v ≤ 1 then (1 : ℝ) else 0) + b * d v) := by
    apply Finset.sum_le_sum
    intro v _
    by_cases h : b * d v ≤ 1
    · simp only [if_pos h]
      have hd : 0 ≤ d v := Nat.cast_nonneg _
      linarith only [mul_nonneg hb hd]
    · simp only [if_neg h, zero_add]
      exact le_of_lt (lt_of_not_ge h)
  rw [Finset.sum_add_distrib, ← hR, ← Finset.mul_sum] at hsum
  have hsize : (S.card : ℝ) ≤ R.card + b * ∑ v ∈ S, d v := by simpa using hsum
  refine ⟨R, hRS, ?_, ?_⟩
  · change (S.card : ℝ) - b * (∑ v ∈ S, d v) ≤ R.card
    linarith only [hsize]
  · intro v hv
    have hc : (R.filter (G.Adj v)).card ≤ (S.filter (G.Adj v)).card :=
      Finset.card_le_card fun _ h => Finset.mem_filter.mpr
        ⟨hRS (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hb).trans
      (show b * d v ≤ 1 from (Finset.mem_filter.mp hv).2)

theorem thinning_delete_sets {V : Type*} [DecidableEq V]
    (S : Finset V) (F : Finset (Finset V)) (hn : ∀ C ∈ F, C.Nonempty) :
    ∃ U ⊆ S, S.card ≤ U.card + (F.filter (· ⊆ S)).card ∧
      ∀ C ∈ F, ¬ C ⊆ U := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨S, fun _ h => h, by simp, by simp⟩
  | @insert C F hCF ih =>
    obtain ⟨U, hUS, hcard, hfree⟩ :=
      ih (fun X hX => hn X (Finset.mem_insert_of_mem hX))
    by_cases hCU : C ⊆ U
    · obtain ⟨v, hv⟩ := hn C (Finset.mem_insert_self _ _)
      have he := Finset.card_erase_add_one (hCU hv)
      have hCS : C ⊆ S := fun _ h => hUS (hCU h)
      have hcnt : ((insert C F).filter (· ⊆ S)).card =
          (F.filter (· ⊆ S)).card + 1 := by
        simp [Finset.filter_insert, hCS, hCF]
      refine ⟨U.erase v, fun _ h => hUS (Finset.mem_of_mem_erase h), by omega, ?_⟩
      intro X hX hsub
      rcases Finset.mem_insert.mp hX with e | hX
      · subst X
        exact (Finset.mem_erase.mp (hsub hv)).1 rfl
      · exact hfree X hX (fun _ h => Finset.mem_of_mem_erase (hsub h))
    · have hcnt : (F.filter (· ⊆ S)).card ≤ ((insert C F).filter (· ⊆ S)).card := by
        by_cases h : C ⊆ S <;> simp [Finset.filter_insert, h, hCF]
      refine ⟨U, hUS, by omega, ?_⟩
      intro X hX
      rcases Finset.mem_insert.mp hX with e | hX
      · simpa only [e] using hCU
      · exact hfree X hX

theorem thinning_sparse_remainder {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V)
    (F : Finset (Finset V)) (t : ℕ) (ht : 0 < t)
    (D p : ℝ) (hD : 0 < D) (hp : 0 < p) (hp1 : p ≤ 1)
    (hdeg : (∑ v ∈ W, ((W.filter (G.Adj v)).card : ℝ)) ≤ D * W.card)
    (hF : ∀ X ∈ F, X ⊆ W ∧ X.card = t)
    (hfew : p^t * F.card ≤ p * W.card / 4) :
    ∃ U ⊆ W, p * W.card / 2 ≤ U.card ∧
        (∀ v ∈ U, ((U.filter (G.Adj v)).card : ℝ) ≤ 4 * p * D) ∧
        ∀ C ∈ F, ¬ C ⊆ U := by
  classical
  let b := 1 / (4*p*D)
  have hb : 0 < b := by dsimp [b]; positivity
  have hcost : b * p^2 * (∑ v ∈ W, ((W.filter (G.Adj v)).card : ℝ)) ≤
      p * W.card / 4 := calc
    _ ≤ b * p^2 * (D * W.card) := mul_le_mul_of_nonneg_left hdeg (by positivity)
    _ = _ := by dsimp [b]; field_simp [hp.ne', hD.ne'] <;> ring
  obtain ⟨S, hSW, hs⟩ := thinning_graph_sample G W F t p b hp.le hp1 hF
  obtain ⟨R, hRS, hr, hrd⟩ := thinning_prune G S b hb.le
  obtain ⟨U, hUR, hu, hfree⟩ := thinning_delete_sets R F (fun C hC =>
    Finset.card_pos.mp (by rw [(hF C hC).2]; exact ht))
  have hcnt : (F.filter (· ⊆ R)).card ≤ (F.filter (· ⊆ S)).card :=
    Finset.card_le_card fun C hC => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hC).1, fun _ hx => hRS ((Finset.mem_filter.mp hC).2 hx)⟩
  have hsize : (R.card : ℝ) ≤ U.card + ((F.filter (· ⊆ S)).card : ℝ) := by
    exact_mod_cast (show R.card ≤ U.card + (F.filter (· ⊆ S)).card by omega)
  refine ⟨U, fun _ hx => hSW (hRS (hUR hx)), by linarith only [hs, hr, hsize, hfew, hcost],
    ?_, hfree⟩
  intro v hv
  have hc : (U.filter (G.Adj v)).card ≤ (R.filter (G.Adj v)).card :=
    Finset.card_le_card fun x hx => Finset.mem_filter.mpr
      ⟨hUR (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  have hbd : b * (4*p*D) = 1 := by dsimp [b]; field_simp
  have hle : b * ((U.filter (G.Adj v)).card : ℝ) ≤ b * (4*p*D) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hb.le).trans
      ((hrd v (hUR hv)).trans_eq hbd.symm)
  by_contra! hbad
  exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_left hbad hb)

theorem thinning_uniform_incidence {V : Type*} [DecidableEq V]
    (W : Finset V) (F : Finset (Finset V)) (t : ℕ)
    (hF : ∀ C ∈ F, C ⊆ W ∧ C.card = t) :
    (∑ v ∈ W, (F.filter (fun C => v ∈ C)).card) = F.card * t := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _C ∈ F, t := by
      apply Finset.sum_congr rfl
      intro C hC
      rw [← Finset.card_filter]
      have he : W.filter (fun v => v ∈ C) = C := by
        ext v
        exact Finset.mem_filter.trans
          ⟨And.right, fun hv => ⟨(hF C hC).1 hv, hv⟩⟩
      rw [he, (hF C hC).2]
    _ = _ := by simp



end Problem
