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

namespace BookFlag

def Indep {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

noncomputable def faces {V : Type} (G : SimpleGraph V) (S : Finset V) :
    Finset (Finset V) := by
  classical
  exact S.powerset.filter (Indep G)

noncomputable def available {V : Type} (G : SimpleGraph V) (T S : Finset V) :
    Finset V := by
  classical
  exact S.filter (fun x => ∀ y ∈ T, ¬ G.Adj x y)

theorem restrict_iff {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (T S J : Finset V) (hT : Indep G T) :
    J ⊆ S ∧ Indep G (T ∪ J) ↔ J ∈ faces G (available G T S) := by
  classical
  simp only [faces, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hJS, hI⟩
    constructor
    · intro x hx
      exact Finset.mem_filter.mpr ⟨hJS hx, fun y hy =>
        hI x (Finset.mem_union_right _ hx) y (Finset.mem_union_left _ hy)⟩
    · intro x hx y hy
      exact hI x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)
  · rintro ⟨hJA, hJ⟩
    have ha : ∀ x ∈ J, x ∈ S ∧ ∀ y ∈ T, ¬ G.Adj x y :=
      fun x hx => Finset.mem_filter.mp (hJA hx)
    refine ⟨fun x hx => (ha x hx).1, ?_⟩
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact hT x hx y hy
    · exact fun h => (ha y hy).2 x hx h.symm
    · exact (ha x hx).2 y hy
    · exact hJ x hx y hy

theorem available_union {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (T C E : Finset V) :
    available G T (C ∪ E) = available G T C ∪ available G T E := by
  classical
  exact Finset.filter_union ..

theorem faces_eq {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (C E : Finset V) (hC : Indep G C)
    (hE : ∀ u ∈ E, ∀ v ∈ E, u ≠ v → G.Adj u v)
    (hCE : ∀ x ∈ C, ∀ u ∈ E, G.Adj x u) :
    faces G (C ∪ E) = C.powerset ∪ E.image (fun u => ({u} : Finset V)) := by
  classical
  ext J
  simp only [faces, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro ⟨hsub, hInd⟩
    by_cases h : ∃ u ∈ E, u ∈ J
    · obtain ⟨u, hu, huJ⟩ := h
      refine Or.inr ⟨u, hu, Finset.Subset.antisymm ?_ ?_⟩
      · simpa only [Finset.singleton_subset_iff] using huJ
      · intro x hx
        have hxu : x = u := by
          by_contra hn
          rcases Finset.mem_union.mp (hsub hx) with hxC | hxE
          · exact hInd x hx u huJ (hCE x hxC u hu)
          · exact hInd x hx u huJ (hE x hxE u hu hn)
        exact Finset.mem_singleton.mpr hxu
    · exact Or.inl (fun x hx =>
        (Finset.mem_union.mp (hsub hx)).resolve_right (fun he => h ⟨x, he, hx⟩))
  · rintro (hJC | ⟨u, hu, rfl⟩)
    · exact ⟨fun x hx => Finset.mem_union_left _ (hJC hx),
        fun x hx y hy => hC x (hJC hx) y (hJC hy)⟩
    · constructor
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hu)
      · intro x hx y hy
        obtain rfl := Finset.mem_singleton.mp hx
        obtain rfl := Finset.mem_singleton.mp hy
        simp

theorem partition_count {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (C E : Finset V) (hC : Indep G C)
    (hE : ∀ u ∈ E, ∀ v ∈ E, u ≠ v → G.Adj u v)
    (hCE : ∀ x ∈ C, ∀ u ∈ E, G.Adj x u) :
    (faces G (C ∪ E)).card = 2 ^ C.card + E.card := by
  classical
  have hd : Disjoint C.powerset (E.image (fun u => ({u} : Finset V))) := by
    refine Finset.disjoint_left.mpr ?_
    intro J hJC hJE
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hJE
    have huC := Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hJC)
    simpa using hCE u huC u hu
  rw [faces_eq G C E hC hE hCE, Finset.card_union_of_disjoint hd,
    Finset.card_powerset, Finset.card_image_of_injective]
  intro u v huv
  simpa using huv

theorem marked_count {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (C E : Finset V) (hC : Indep G C)
    (hE : ∀ u ∈ E, ∀ v ∈ E, u ≠ v → G.Adj u v)
    (hCE : ∀ x ∈ C, ∀ u ∈ E, G.Adj x u) {x : V} (hx : x ∈ C) :
    ((faces G (C ∪ E)).filter (fun J => x ∈ J)).card = 2^(C.card - 1) := by
  classical
  have hxE : x ∉ E := by
    intro he
    simpa using hCE x hx x he
  have hf : (faces G (C ∪ E)).filter (fun J => x ∈ J) =
      (C.erase x).powerset.image (fun J => insert x J) := by
    rw [faces_eq G C E hC hE hCE]
    ext J
    constructor
    · intro h
      obtain ⟨hmem, hxJ⟩ := Finset.mem_filter.mp h
      have hJC : J ⊆ C := by
        rcases Finset.mem_union.mp hmem with hp | he
        · exact Finset.mem_powerset.mp hp
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
          exact (hxE ((Finset.mem_singleton.mp hxJ).symm ▸ hu)).elim
      refine Finset.mem_image.mpr ⟨J.erase x, Finset.mem_powerset.mpr ?_,
        Finset.insert_erase hxJ⟩
      intro y hy
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, hJC (Finset.mem_erase.mp hy).2⟩
    · intro h
      obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp h
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_powerset.mpr ?_),
        Finset.mem_insert_self _ _⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hK hy)).2
  rw [hf, Finset.card_image_of_injOn, Finset.card_powerset, Finset.card_erase_of_mem hx]
  intro A hA B hB hab
  have hnA : x ∉ A := fun ha => (Finset.mem_erase.mp (Finset.mem_powerset.mp hA ha)).1 rfl
  have hnB : x ∉ B := fun hb => (Finset.mem_erase.mp (Finset.mem_powerset.mp hB hb)).1 rfl
  simpa [hnA, hnB] using congrArg (fun J : Finset V => J.erase x) hab

theorem endpoint_count {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (C E : Finset V) (hC : Indep G C)
    (hE : ∀ u ∈ E, ∀ v ∈ E, u ≠ v → G.Adj u v)
    (hCE : ∀ x ∈ C, ∀ u ∈ E, G.Adj x u) {u : V} (hu : u ∈ E) :
    ((faces G (C ∪ E)).filter (fun J => u ∈ J)).card = 1 := by
  classical
  have hn : u ∉ C := fun hc => (G.loopless.irrefl u) (hCE u hc u hu)
  have heq : (faces G (C ∪ E)).filter (fun J => u ∈ J) = {{u}} := by
    rw [faces_eq G C E hC hE hCE]
    ext J
    constructor
    · intro h
      obtain ⟨hj, huj⟩ := Finset.mem_filter.mp h
      rcases Finset.mem_union.mp hj with hp | hi
      · exact (hn (Finset.mem_powerset.mp hp huj)).elim
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
        obtain rfl := Finset.mem_singleton.mp huj
        simp
    · intro h
      obtain rfl := Finset.mem_singleton.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨u, hu, rfl⟩), Finset.mem_singleton_self u⟩
  simp [heq]

end BookFlag



end Problem
