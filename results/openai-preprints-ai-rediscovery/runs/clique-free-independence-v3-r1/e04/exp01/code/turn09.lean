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

namespace BookPalm

def Ind {V : Type} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ y ∈ T, ∀ z ∈ T, ¬ G.Adj y z

noncomputable def free {V : Type} (G : SimpleGraph V) (C T : Finset V) : Finset V := by
  classical
  exact C.filter (fun y => ∀ z ∈ T, ¬ G.Adj y z)

noncomputable def sources {V : Type} [Fintype V] (G : SimpleGraph V)
    (C : Finset V) (u x : V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun T : Finset V =>
    Ind G T ∧ u ∉ T ∧ Disjoint T C ∧
    (∀ z ∈ T, ¬ G.Adj u z) ∧ x ∈ free G C T)

noncomputable def targets {V : Type} [Fintype V] (G : SimpleGraph V)
    (C : Finset V) (u x : V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun J : Finset V =>
    Ind G J ∧ x ∈ J ∧ ∀ z ∈ J \ C, ¬ G.Adj u z)

noncomputable def singletonStates {V : Type} [Fintype V] (G : SimpleGraph V)
    (u x : V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun I : Finset V =>
    Ind G I ∧ u ∈ I ∧ ∀ z ∈ I, G.Adj x z → z = u)

section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (C : Finset V) (u x : V)

theorem mem_free (T : Finset V) (y : V) :
    y ∈ free G C T ↔ y ∈ C ∧ ∀ z ∈ T, ¬ G.Adj y z := by classical simp [free]

theorem mem_sources (T : Finset V) : T ∈ sources G C u x ↔
    Ind G T ∧ u ∉ T ∧ Disjoint T C ∧
      (∀ z ∈ T, ¬ G.Adj u z) ∧ x ∈ free G C T := by classical simp [sources]

theorem mem_targets (J : Finset V) : J ∈ targets G C u x ↔
    Ind G J ∧ x ∈ J ∧ ∀ z ∈ J \ C, ¬ G.Adj u z := by classical simp [targets]

theorem mem_singletons (I : Finset V) : I ∈ singletonStates G u x ↔
    Ind G I ∧ u ∈ I ∧ ∀ z ∈ I, G.Adj x z → z = u := by classical simp [singletonStates]

theorem singleton_image (hx : x ∈ C) (hCu : ∀ y ∈ C, G.Adj y u) :
    singletonStates G u x = (sources G C u x).image (insert u) := by
  classical
  ext I
  constructor
  · intro h
    obtain ⟨hI,hu,hone⟩ := (mem_singletons G u x I).mp h
    refine Finset.mem_image.mpr ⟨I.erase u, (mem_sources G C u x _).mpr ?_, Finset.insert_erase hu⟩
    refine ⟨fun y hy z hz => hI y (Finset.mem_erase.mp hy).2 z (Finset.mem_erase.mp hz).2,
      Finset.notMem_erase _ _, ?_, fun z hz => hI u hu z (Finset.mem_erase.mp hz).2,
      (mem_free G C _ x).mpr ⟨hx, ?_⟩⟩
    · exact Finset.disjoint_left.mpr fun y hy hyC =>
        hI y (Finset.mem_erase.mp hy).2 u hu (hCu y hyC)
    · exact fun z hz hAdj => (Finset.mem_erase.mp hz).1 (hone z (Finset.mem_erase.mp hz).2 hAdj)
  · intro h
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hi,_,_,hu,hx'⟩ := (mem_sources G C u x _).mp hT
    have hfree := ((mem_free G C _ x).mp hx').2
    apply (mem_singletons G u x _).mpr
    refine ⟨?_, Finset.mem_insert_self _ _, ?_⟩
    · intro y hy z hz
      rcases Finset.mem_insert.mp hy with ey | hyt <;>
        rcases Finset.mem_insert.mp hz with ez | hzt
      · simp [ey,ez]
      · simpa only [ey] using hu z hzt
      · rw [ez]
        exact fun h => hu y hyt h.symm
      · exact hi y hyt z hzt
    · intro z hz ha
      exact (Finset.mem_insert.mp hz).resolve_right (fun ht => hfree z ht ha)

theorem palm_exact (hx : x ∈ C) (hCu : ∀ y ∈ C, G.Adj y u) (hC : Ind G C) :
    (targets G C u x).card =
      ∑ T ∈ sources G C u x, 2 ^ ((free G C T).erase x).card := by
  classical
  let S := (sources G C u x).sigma (fun T => ((free G C T).erase x).powerset)
  let f (p : Sigma (fun _ : Finset V => Finset V)) := p.1 ∪ insert x p.2
  let g (J : Finset V) : Sigma (fun _ : Finset V => Finset V) :=
    ⟨J \ C, (J ∩ C).erase x⟩
  have inv : ∀ p ∈ S, g (f p) = p := by
    rintro ⟨T,K⟩ hp
    obtain ⟨ht,hk⟩ := Finset.mem_sigma.mp hp
    have hks := Finset.mem_powerset.mp hk
    have hkC : ∀ y ∈ K, y ∈ C := fun y hy =>
      ((mem_free G C T y).mp (Finset.mem_erase.mp (hks hy)).2).1
    have hkx : x ∉ K := fun h => (Finset.mem_erase.mp (hks h)).1 rfl
    have htC : ∀ y ∈ T, y ∉ C := fun _ hy =>
      Finset.disjoint_left.mp ((mem_sources G C u x T).mp ht).2.2.1 hy
    have h1 : (T ∪ insert x K) \ C = T := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert]
      grind
    have h2 : ((T ∪ insert x K) ∩ C).erase x = K := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_union, Finset.mem_insert]
      grind
    change (⟨(T ∪ insert x K) \ C, ((T ∪ insert x K) ∩ C).erase x⟩ :
      Sigma (fun _ : Finset V => Finset V)) = ⟨T,K⟩
    rw [h1,h2]
  have eqn : targets G C u x = S.image f := by
    ext J
    constructor
    · intro hJ
      obtain ⟨hI, hxJ, huv⟩ := (mem_targets G C u x _).mp hJ
      let T := J \ C
      let K := (J ∩ C).erase x
      have hTJ : T ⊆ J := fun _ hz => (Finset.mem_sdiff.mp hz).1
      have hT : T ∈ sources G C u x := by
        apply (mem_sources G C u x T).mpr
        refine ⟨fun y hy z hz => hI y (hTJ hy) z (hTJ hz),
          fun hu => hI x hxJ u (hTJ hu) (hCu x hx),
          Finset.disjoint_left.mpr (fun z hz => (Finset.mem_sdiff.mp hz).2),
          huv, (mem_free G C T x).mpr ⟨hx, fun z hz => hI x hxJ z (hTJ hz)⟩⟩
      have hK : K ⊆ (free G C T).erase x := by
        intro y hy
        obtain ⟨hne, hcap⟩ := Finset.mem_erase.mp hy
        obtain ⟨hyJ, hyC⟩ := Finset.mem_inter.mp hcap
        exact Finset.mem_erase.mpr ⟨hne, (mem_free G C T y).mpr
          ⟨hyC, fun z hz => hI y hyJ z (hTJ hz)⟩⟩
      refine Finset.mem_image.mpr ⟨⟨T,K⟩, Finset.mem_sigma.mpr
        ⟨hT, Finset.mem_powerset.mpr hK⟩, ?_⟩
      change T ∪ insert x K = J
      ext y
      simp only [T, K, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_erase, Finset.mem_inter]
      grind
    · intro h
      obtain ⟨⟨T,K⟩, hp, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ht, hk⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hT, _, _, hu, hxf⟩ := (mem_sources G C u x T).mp ht
      have hf : insert x K ⊆ free G C T := Finset.insert_subset_iff.mpr
        ⟨hxf, fun y hy => (Finset.mem_erase.mp (Finset.mem_powerset.mp hk hy)).2⟩
      have hc : ∀ y ∈ insert x K, y ∈ C := fun y hy => ((mem_free G C T y).mp (hf hy)).1
      have hcross : ∀ y ∈ insert x K, ∀ z ∈ T, ¬ G.Adj y z :=
        fun y hy => ((mem_free G C T y).mp (hf hy)).2
      apply (mem_targets G C u x _).mpr
      change Ind G (T ∪ insert x K) ∧ x ∈ T ∪ insert x K ∧ _
      refine ⟨?_, Finset.mem_union_right _ (Finset.mem_insert_self _ _), ?_⟩
      · intro y hy z hz
        rcases Finset.mem_union.mp hy with hy | hy <;>
          rcases Finset.mem_union.mp hz with hz | hz
        · exact hT y hy z hz
        · exact fun h => hcross z hz y hy h.symm
        · exact hcross y hy z hz
        · exact hC y (hc y hy) z (hc z hz)
      · intro z hz
        obtain ⟨hz', hzC⟩ := Finset.mem_sdiff.mp hz
        exact hu z ((Finset.mem_union.mp hz').resolve_right (fun h => hzC (hc z h)))
  rw [eqn, Finset.card_image_of_injOn]
  · simp [S, Finset.card_sigma]
  · intro p hp q hq hpq
    exact (inv p hp).symm.trans ((congrArg g hpq).trans (inv q hq))

theorem singleton_moment (hx : x ∈ C) (hCu : ∀ y ∈ C, G.Adj y u) (hC : Ind G C) :
    ∑ I ∈ singletonStates G u x, 2 ^ ((free G C (I.erase u)).erase x).card =
      (targets G C u x).card := by
  classical
  have hn : ∀ T ∈ sources G C u x, u ∉ T := fun T ht => ((mem_sources G C u x T).mp ht).2.1
  rw [palm_exact G C u x hx hCu hC, singleton_image G C u x hx hCu, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro T ht
    simp [hn T ht]
  · intro A hA B hB hab
    simpa [hn A hA, hn B hB] using congrArg (fun J : Finset V => J.erase u) hab

end
end BookPalm



end Problem
