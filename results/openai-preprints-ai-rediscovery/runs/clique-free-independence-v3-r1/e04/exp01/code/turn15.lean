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

namespace BookRoot

def Independent {V : Type} (G : SimpleGraph V) (J : Finset V) : Prop :=
  ∀ y ∈ J, ∀ z ∈ J, ¬ G.Adj y z

noncomputable def states {V : Type} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.filter (Independent G)

noncomputable def privates {V : Type} [Fintype V] (G : SimpleGraph V)
    (I : Finset V) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun y => G.Adj x y ∧ ∀ z ∈ I, G.Adj y z → z = x)

theorem mem_states {V : Type} [Fintype V] (G : SimpleGraph V) (I : Finset V) :
    I ∈ states G ↔ Independent G I := by classical simp [states]

theorem mem_privates {V : Type} [Fintype V] (G : SimpleGraph V) (I : Finset V)
    (x y : V) : y ∈ privates G I x ↔ G.Adj x y ∧ ∀ z ∈ I, G.Adj y z → z = x := by
  classical simp [privates]

theorem root_replacements {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (x : V) (S : Finset (Finset V)) (Q : Finset V → Finset V)
    (hS : ∀ I ∈ S, I ∈ states G ∧ x ∈ I)
    (hQ : ∀ I ∈ S, Q I ⊆ privates G I x ∧ Independent G (Q I)) :
    ∑ I ∈ S, 2^(Q I).card ≤ (states G).card := by
  classical
  let N := Finset.univ.filter (G.Adj x)
  let domain := S.sigma (fun I => (Q I).powerset)
  let f (p : Sigma (fun _ : Finset V => Finset V)) := p.1.erase x ∪ p.2
  let g (J : Finset V) : Sigma (fun _ : Finset V => Finset V) :=
    ⟨insert x (J \ N), J ∩ N⟩
  have inv : ∀ p ∈ domain, g (f p) = p := by
    rintro ⟨I,K⟩ hp
    obtain ⟨hi,hk⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hI,hx⟩ := hS I hi
    have ind := (mem_states G I).mp hI
    have hkn : K ⊆ N := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((mem_privates G I x y).mp ((hQ I hi).1 (Finset.mem_powerset.mp hk hy))).1⟩
    have hin : ∀ y ∈ I, y ∉ N := fun y hy hn =>
      ind x hx y hy (Finset.mem_filter.mp hn).2
    have he : (I.erase x ∪ K) \ N = I.erase x := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]
      grind
    have hi' : (I.erase x ∪ K) ∩ N = K := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_erase]
      grind
    change (⟨insert x ((I.erase x ∪ K) \ N), (I.erase x ∪ K) ∩ N⟩ :
      Sigma (fun _ : Finset V => Finset V)) = ⟨I,K⟩
    rw [he, hi', Finset.insert_erase hx]
  have sub : domain.image f ⊆ states G := by
    intro J hj
    obtain ⟨⟨I,K⟩,hp,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hi,hk⟩ := Finset.mem_sigma.mp hp
    have hind := (mem_states G I).mp (hS I hi).1
    have hfree (y : V) (hy : y ∈ K) : ∀ z ∈ I, G.Adj y z → z = x :=
      ((mem_privates G I x y).mp ((hQ I hi).1 (Finset.mem_powerset.mp hk hy))).2
    apply (mem_states G _).mpr
    change Independent G (I.erase x ∪ K)
    intro y hy z hz
    rcases Finset.mem_union.mp hy with hy | hy <;>
      rcases Finset.mem_union.mp hz with hz | hz
    · exact hind y (Finset.mem_erase.mp hy).2 z (Finset.mem_erase.mp hz).2
    · exact fun h => (Finset.mem_erase.mp hy).1
        (hfree z hz y (Finset.mem_erase.mp hy).2 h.symm)
    · exact fun h => (Finset.mem_erase.mp hz).1
        (hfree y hy z (Finset.mem_erase.mp hz).2 h)
    · exact (hQ I hi).2 y (Finset.mem_powerset.mp hk hy) z (Finset.mem_powerset.mp hk hz)
  calc
    _ = domain.card := by simp [domain, Finset.card_sigma]
    _ = (domain.image f).card := by
      symm
      apply Finset.card_image_of_injOn
      intro p hp q hq he
      exact (inv p hp).symm.trans ((congrArg g he).trans (inv q hq))
    _ ≤ _ := Finset.card_le_card sub

theorem private_tail {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (x : V) (S : Finset (Finset V)) (m : ℕ)
    (hS : ∀ I ∈ S, I ∈ states G ∧ x ∈ I)
    (hQ : ∀ I ∈ S, ∃ Q ⊆ privates G I x, Independent G Q ∧ m ≤ Q.card) :
    S.card * 2^m ≤ (states G).card := by
  classical
  have chooseQ : ∀ I : Finset V, ∃ Q : Finset V, I ∈ S →
      Q ⊆ privates G I x ∧ Independent G Q ∧ m ≤ Q.card := by
    intro I
    by_cases h : I ∈ S
    · obtain ⟨Q,h1,h2,h3⟩ := hQ I h
      exact ⟨Q,fun _ => ⟨h1,h2,h3⟩⟩
    · exact ⟨∅,fun hi => (h hi).elim⟩
  choose Q h using chooseQ
  calc
    _ = ∑ _I ∈ S, 2^m := by simp
    _ ≤ ∑ I ∈ S, 2^(Q I).card := Finset.sum_le_sum fun I hi =>
      Nat.pow_le_pow_right (by decide) (h I hi).2.2
    _ ≤ _ := root_replacements G x S Q hS (fun I hi => ⟨(h I hi).1,(h I hi).2.1⟩)

end BookRoot



end Problem
