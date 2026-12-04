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

-- from e05/library/l00
namespace Problem.IncidenceAxes

abbrev Layer (A F : Type*) := A × F × F

variable {A F : Type*} [Field F]

def Step (f : A → F) (i : F) (x y : Layer A F) : Prop :=
  y.2.1 - x.2.1 = i * (f y.1 - f x.1) ∧
  y.2.2 - x.2.2 = i^2 * (f y.1 - f x.1)

private theorem first_ne (f : A → F) (hf : Function.Injective f) {i : F}
    {x y : Layer A F} (h : Step f i x y) (hne : x ≠ y) :
    f y.1 - f x.1 ≠ 0 := by
  intro hzero
  have ha : y.1 = x.1 := hf (sub_eq_zero.mp hzero)
  have hb : y.2.1 = x.2.1 := sub_eq_zero.mp (by simpa only [hzero, mul_zero] using h.1)
  have hc : y.2.2 = x.2.2 := sub_eq_zero.mp (by simpa only [hzero, mul_zero] using h.2)
  exact hne (Prod.ext ha.symm (Prod.ext hb.symm hc.symm))

variable {f : A → F}

theorem triangle_axes (hf : Function.Injective f) {i j k : F} {x y z : Layer A F}
    (h : Step f i x y) (u : Step f j x z) (v : Step f k y z) (hne : x ≠ y) :
    i = j ∨ i = k := by
  have he : (i-j) * (i-k) * (f y.1 - f x.1) = 0 := by
    linear_combination -h.2 + (j+k)*h.1 + u.2 - (j+k)*u.1 - v.2 + (j+k)*v.1
  have he' := (mul_eq_zero.mp he).resolve_right (first_ne f hf h hne)
  exact (mul_eq_zero.mp he').imp sub_eq_zero.mp sub_eq_zero.mp

end Problem.IncidenceAxes

noncomputable def sampleMean {V : Type*} (W : Finset V) (f : Finset V → ℝ)
    (p : ℝ) : ℝ :=
  ∑ S ∈ W.powerset, p ^ S.card * (1-p) ^ (W.card - S.card) * f S

theorem sampleMean_insert {V : Type*} [DecidableEq V] {W : Finset V} {v : V}
    (hv : v ∉ W) (f : Finset V → ℝ) (p : ℝ) :
    sampleMean (insert v W) f p =
      (1-p) * sampleMean W f p + p * sampleMean W (fun S => f (insert v S)) p := by
  unfold sampleMean
  rw [Finset.sum_powerset_insert hv, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro S hS
    have hc := Finset.card_le_card (Finset.mem_powerset.mp hS)
    rw [Finset.card_insert_of_notMem hv, show W.card+1-S.card = W.card-S.card+1 by omega,
      pow_succ]
    ring
  · apply Finset.sum_congr rfl
    intro S hS
    have hvS : v ∉ S := fun h => hv (Finset.mem_powerset.mp hS h)
    rw [Finset.card_insert_of_notMem hv, Finset.card_insert_of_notMem hvS,
      Nat.add_sub_add_right, pow_succ]
    ring

noncomputable def deletionSum {V : Type*} [DecidableEq V] (f : Finset V → ℝ)
    (S : Finset V) : ℝ :=
  ∑ v ∈ S, (f S - f (S.erase v))

theorem deletionSum_insert {V : Type*} [DecidableEq V] {S : Finset V} {v : V}
    (hv : v ∉ S) (f : Finset V → ℝ) :
    deletionSum f (insert v S) =
      f (insert v S) - f S + deletionSum (fun T => f (insert v T)) S := by
  unfold deletionSum
  rw [Finset.sum_insert hv, Finset.erase_insert hv]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  have huv : u ≠ v := fun e => hv (e ▸ hu)
  rw [Finset.erase_insert_of_ne huv.symm]

theorem sampleMean_deletion_insert {V : Type*} [DecidableEq V] {W : Finset V} {v : V}
    (hv : v ∉ W) (f : Finset V → ℝ) (p : ℝ) :
    sampleMean W (fun S => deletionSum f (insert v S)) p =
      sampleMean W (fun S => f (insert v S)) p - sampleMean W f p +
      sampleMean W (deletionSum (fun T => f (insert v T))) p := by
  unfold sampleMean
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  have hvS : v ∉ S := fun h => hv (Finset.mem_powerset.mp hS h)
  dsimp only
  rw [deletionSum_insert hvS]
  ring

theorem sampleMean_derivative_witness {V : Type*} [DecidableEq V] (W : Finset V)
    (f : Finset V → ℝ) (p : ℝ) :
    ∃ d : ℝ, HasDerivAt (sampleMean W f) d p ∧
      p * d = sampleMean W (deletionSum f) p := by
  induction W using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨0, ?_, ?_⟩
    · have h : sampleMean (∅ : Finset V) f = fun _ => f ∅ := by
        funext q
        simp [sampleMean]
      rw [h]
      exact hasDerivAt_const _ _
    · simp [sampleMean, deletionSum]
  | @insert v W hv ih =>
    obtain ⟨d₀, hd₀, he₀⟩ := ih f
    obtain ⟨d₁, hd₁, he₁⟩ := ih (fun S => f (insert v S))
    have hsplit : sampleMean (insert v W) f =
        fun q => (1-q) * sampleMean W f q +
          q * sampleMean W (fun S => f (insert v S)) q :=
      funext (sampleMean_insert hv f)
    have hd := (((hasDerivAt_id p).const_sub 1).fun_mul hd₀).fun_add
      ((hasDerivAt_id p).fun_mul hd₁)
    rw [hsplit]
    refine ⟨_, hd, ?_⟩
    rw [sampleMean_insert hv, sampleMean_deletion_insert hv]
    dsimp only [id_eq]
    linear_combination (1-p) * he₀ + p * he₁

theorem sampleMean_derivative_identity {V : Type*} [DecidableEq V] (W : Finset V)
    (f : Finset V → ℝ) (p : ℝ) :
    p * deriv (sampleMean W f) p = sampleMean W (deletionSum f) p := by
  obtain ⟨d, hd, he⟩ := sampleMean_derivative_witness W f p
  rwa [hd.deriv]

section
variable {V : Type*} (G : SimpleGraph V)

noncomputable def indepCandidates (S : Finset V) : Finset (Finset V) := by
  classical
  exact S.powerset.filter (fun I => G.IsIndepSet (I : Set V))

theorem mem_indepCandidates {S I : Finset V} :
    I ∈ indepCandidates G S ↔ I ⊆ S ∧ G.IsIndepSet (I : Set V) := by
  classical
  simp [indepCandidates]

noncomputable def rankOn (S : Finset V) : ℕ :=
  (indepCandidates G S).sup Finset.card

theorem card_le_rankOn {S I : Finset V} (hI : I ∈ indepCandidates G S) :
    I.card ≤ rankOn G S :=
  Finset.le_sup (f := Finset.card) hI

theorem rankOn_attained (S : Finset V) :
    ∃ I ∈ indepCandidates G S, I.card = rankOn G S := by
  classical
  have hne : (indepCandidates G S).Nonempty :=
    ⟨∅, (mem_indepCandidates G).mpr ⟨Finset.empty_subset _, by simp⟩⟩
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  exact ⟨I, hI, le_antisymm (card_le_rankOn G hI) (Finset.sup_le hmax)⟩

theorem rankOn_mono {S T : Finset V} (h : S ⊆ T) :
    rankOn G S ≤ rankOn G T := by
  obtain ⟨I, hI, he⟩ := rankOn_attained G S
  obtain ⟨hIS, hind⟩ := (mem_indepCandidates G).mp hI
  rw [← he]
  exact card_le_rankOn G ((mem_indepCandidates G).mpr ⟨hIS.trans h, hind⟩)

noncomputable def essentialOn (S : Finset V) : Finset V := by
  classical
  exact S.filter (fun v => ∀ I ∈ indepCandidates G S, I.card = rankOn G S → v ∈ I)

theorem mem_essentialOn {S : Finset V} {v : V} :
    v ∈ essentialOn G S ↔
      v ∈ S ∧ ∀ I ∈ indepCandidates G S, I.card = rankOn G S → v ∈ I := by
  classical
  simp only [essentialOn, Finset.mem_filter]

theorem rankOn_erase_indicator [DecidableEq V] {S : Finset V} {v : V} (hv : v ∈ S) :
    (rankOn G S : ℝ) - (rankOn G (S.erase v) : ℝ) =
      if v ∈ essentialOn G S then 1 else 0 := by
  classical
  obtain ⟨I, hI, hcard⟩ := rankOn_attained G S
  obtain ⟨hIS, hind⟩ := (mem_indepCandidates G).mp hI
  have hle := rankOn_mono G (Finset.erase_subset v S)
  by_cases h : v ∈ essentialOn G S
  · rw [if_pos h]
    have hall := ((mem_essentialOn G).mp h).2
    have hvI := hall I hI hcard
    have hE : I.erase v ∈ indepCandidates G (S.erase v) := by
      apply (mem_indepCandidates G).mpr
      exact ⟨Finset.erase_subset_erase v hIS,
        fun _ ha _ hb hab => hind (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hb).2 hab⟩
    have hlow := card_le_rankOn G hE
    rw [Finset.card_erase_of_mem hvI, hcard] at hlow
    have hne : rankOn G (S.erase v) ≠ rankOn G S := by
      intro he
      obtain ⟨J, hJ, hJc⟩ := rankOn_attained G (S.erase v)
      obtain ⟨hJS, hJi⟩ := (mem_indepCandidates G).mp hJ
      have hJS' : J ∈ indepCandidates G S :=
        (mem_indepCandidates G).mpr ⟨hJS.trans (Finset.erase_subset _ _), hJi⟩
      exact Finset.notMem_erase v S (hJS (hall J hJS' (hJc.trans he)))
    have he : rankOn G S = rankOn G (S.erase v) + 1 := by omega
    rw [he, Nat.cast_add, Nat.cast_one]
    ring
  · rw [if_neg h]
    have hex : ¬ ∀ I ∈ indepCandidates G S, I.card = rankOn G S → v ∈ I :=
      fun hall => h ((mem_essentialOn G).mpr ⟨hv, hall⟩)
    push_neg at hex
    obtain ⟨J, hJ, hJc, hvJ⟩ := hex
    obtain ⟨hJS, hJi⟩ := (mem_indepCandidates G).mp hJ
    have hJE : J ∈ indepCandidates G (S.erase v) :=
      (mem_indepCandidates G).mpr ⟨fun x hx =>
        Finset.mem_erase.mpr ⟨fun he => hvJ (he ▸ hx), hJS hx⟩, hJi⟩
    have hge := card_le_rankOn G hJE
    rw [hJc] at hge
    rw [le_antisymm hge hle, sub_self]

theorem deletionSum_rankOn [DecidableEq V] (S : Finset V) :
    deletionSum (fun T => (rankOn G T : ℝ)) S = ((essentialOn G S).card : ℝ) := by
  classical
  have he : S.filter (fun v => v ∈ essentialOn G S) = essentialOn G S := by
    ext v
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨((mem_essentialOn G).mp h).1, h⟩⟩
  calc
    _ = ∑ v ∈ S, (if v ∈ essentialOn G S then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl (fun v hv => rankOn_erase_indicator G hv)
    _ = _ := by rw [Finset.sum_boole, he]

theorem essential_derivative_identity (W : Finset V) (p : ℝ) :
    p * deriv (sampleMean W (fun S => (rankOn G S : ℝ))) p =
      sampleMean W (fun S => ((essentialOn G S).card : ℝ)) p := by
  classical
  rw [sampleMean_derivative_identity]
  exact congrArg (fun f => sampleMean W f p) (funext (deletionSum_rankOn G))

end



end Problem
