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

open scoped BigOperators Classical Sym2

private theorem section_fst_injOn {A B : Type} (f : A → B) {S : Finset (A × B)}
    (hs : ∀ z ∈ S, f z.1 = z.2) : Set.InjOn Prod.fst (S : Set (A × B)) := by
  intro x hx y hy h
  exact Prod.ext h ((hs x hx).symm.trans ((congrArg f h).trans (hs y hy)))

private theorem section_pattern_bound {A B : Type} [Fintype A] [Fintype B]
    (S : Finset (A × B)) :
    ((Finset.univ : Finset (A → B)).filter
      (fun f => ∀ z ∈ S, f z.1 = z.2)).card * (Fintype.card B)^S.card ≤
        (Fintype.card B)^(Fintype.card A) := by
  classical
  let T := (Finset.univ : Finset (A → B)).filter (fun f => ∀ z ∈ S, f z.1 = z.2)
  change T.card * _ ≤ _
  by_cases hT : T.Nonempty
  · obtain ⟨f₀, hf₀⟩ := hT
    have h₀ : ∀ z ∈ S, f₀ z.1 = z.2 := (Finset.mem_filter.mp hf₀).2
    let D : Finset A := S.image Prod.fst
    have hD : D.card = S.card := Finset.card_image_of_injOn (section_fst_injOn f₀ h₀)
    let g : ↥T → (↥(Dᶜ) → B) := fun f a => f.val a.val
    have hg : Function.Injective g := by
      intro f f' he
      apply Subtype.ext
      funext a
      by_cases ha : a ∈ D
      · obtain ⟨z, hz, hza⟩ := Finset.mem_image.mp (show a ∈ S.image Prod.fst from ha)
        have h₁ := (Finset.mem_filter.mp (show f.val ∈ T from f.property)).2 z hz
        have h₂ := (Finset.mem_filter.mp (show f'.val ∈ T from f'.property)).2 z hz
        rw [← hza]
        exact h₁.trans h₂.symm
      · exact congrFun he ⟨a, Finset.mem_compl.mpr ha⟩
    have hle : T.card ≤ (Fintype.card B)^(Dᶜ).card := by
      rw [Finset.card_compl]
      simpa [Fintype.card_fun] using Fintype.card_le_of_injective g hg
    have hadd : (Dᶜ).card + S.card = Fintype.card A := by
      rw [← hD, Finset.card_compl]
      exact Nat.sub_add_cancel (Finset.card_le_univ D)
    calc
      _ ≤ (Fintype.card B)^(Dᶜ).card * (Fintype.card B)^S.card :=
        Nat.mul_le_mul_right _ hle
      _ = _ := by rw [← pow_add, hadd]
  · have hz : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    simp [hz]

private theorem section_incidence_bound {A B J : Type} [Fintype A] [Fintype B]
    (F : Finset J) (p : J → Finset (A × B)) (s : ℕ)
    (hs : ∀ j ∈ F, (p j).card = s) :
    (∑ f : A → B, (F.filter (fun j => ∀ z ∈ p j, f z.1 = z.2)).card) *
        (Fintype.card B)^s ≤ Fintype.card (A → B) * F.card := by
  classical
  let R := fun (f : A → B) (j : J) => ∀ z ∈ p j, f z.1 = z.2
  have ht : (∑ f : A → B, (F.filter (R f)).card) =
      ∑ j ∈ F, ((Finset.univ : Finset (A → B)).filter (fun f => R f j)).card := by
    calc
      _ = ∑ f : A → B, ∑ j ∈ F, if R f j then (1 : ℕ) else 0 := by simp
      _ = ∑ j ∈ F, ∑ f : A → B, if R f j then (1 : ℕ) else 0 := Finset.sum_comm
      _ = _ := by simp
  change (∑ f : A → B, (F.filter (R f)).card) * _ ≤ _
  rw [ht, Finset.sum_mul]
  calc
    _ ≤ ∑ _j ∈ F, (Fintype.card B)^(Fintype.card A) := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [R, hs j hj] using section_pattern_bound (p j)
    _ = _ := by simp [Nat.mul_comm]

/-- Only independent sets on distinct fibers count against the certificate,
and only edges between distinct fibers count against the edge budget. -/
theorem sparse_transversal_of_few_partial_sections {A B : Type} [Fintype A] [Fintype B]
    [Nonempty B] (G : SimpleGraph (A × B)) (k : ℕ)
    (hfew : 2 * (((Finset.univ : Finset (A × B)).powersetCard k).filter
      (fun S : Finset (A × B) => G.IsIndepSet (S : Set (A × B)) ∧
        Set.InjOn Prod.fst (S : Set (A × B)))).card ≤ (Fintype.card B)^k) :
    ∃ f : A → B, let H := G.comap (fun a => (a, f a))
      (∀ S : Finset A, H.IsIndepSet (S : Set A) → S.card < k) ∧
        H.edgeFinset.card * (Fintype.card B)^2 ≤ 2 * (G.edgeFinset.filter
          (fun e => Set.InjOn Prod.fst (e.toFinset : Set (A × B)))).card := by
  classical
  let F : Finset (Finset (A × B)) := ((Finset.univ : Finset (A × B)).powersetCard k).filter
    (fun S : Finset (A × B) => G.IsIndepSet (S : Set (A × B)) ∧
      Set.InjOn Prod.fst (S : Set (A × B)))
  let U := G.edgeFinset.filter (fun e => Set.InjOn Prod.fst (e.toFinset : Set (A × B)))
  let q := Fintype.card B
  let N := Fintype.card (A → B)
  let i := fun f : A → B => (F.filter (fun S => ∀ z ∈ S, f z.1 = z.2)).card
  let E := fun f : A → B => U.filter (fun e => ∀ z ∈ e.toFinset, f z.1 = z.2)
  have hI : (∑ f, i f) * q^k ≤ N * F.card :=
    section_incidence_bound F id k (fun S hS =>
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2)
  have hedge (e : Sym2 (A × B)) (he : e ∈ G.edgeFinset) : e.toFinset.card = 2 := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : G.Adj x y := by simpa using he
      calc
        _ = ({x, y} : Finset (A × B)).card := by
          apply congrArg Finset.card
          ext v
          simp [eq_comm]
        _ = 2 := by simp [hxy.ne]
  have hE : (∑ f, (E f).card) * q^2 ≤ N * U.card :=
    section_incidence_bound U (fun e => e.toFinset) 2
      (fun e he => hedge e (Finset.mem_filter.mp (show e ∈ U from he)).1)
  have hhalf : 2 * (∑ f, i f) ≤ N := by
    by_contra! h
    have h₁ := Nat.mul_lt_mul_of_pos_right h (pow_pos (Fintype.card_pos : 0 < q) k)
    have h₂ := Nat.mul_le_mul_left 2 hI
    have h₃ := Nat.mul_le_mul_left N (show 2 * F.card ≤ q^k from hfew)
    nlinarith only [h₁, h₂, h₃]
  have hex : ∃ f, i f = 0 ∧ (E f).card * q^2 ≤ 2 * U.card := by
    by_contra hn
    let L := 2 * U.card + 1
    have hall (f : A → B) : L ≤ L * i f + (E f).card * q^2 := by
      by_cases hi : i f = 0
      · have hb : ¬ (E f).card * q^2 ≤ 2 * U.card := fun h => hn ⟨f, hi, h⟩
        dsimp [L]
        omega
      · have h := Nat.mul_le_mul_left L (show 1 ≤ i f by omega)
        simp only [mul_one] at h
        omega
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (A → B))) (fun f _ => hall f)
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.card_univ,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
    change N * L ≤ L * (∑ f, i f) + (∑ f, (E f).card) * q^2 at hsum
    have hmul := Nat.mul_le_mul_right L hhalf
    have hN : 0 < N := Fintype.card_pos
    dsimp only [L] at hsum hmul
    nlinarith only [hsum, hmul, hE, hN]
  obtain ⟨f, hi, he⟩ := hex
  let g := fun a : A => (a, f a)
  let H := G.comap g
  refine ⟨f, ?_, ?_⟩
  · intro S hS
    by_contra! hbad
    obtain ⟨C, hCS, hCk⟩ := Finset.exists_subset_card_eq hbad
    have hg : Function.Injective g := fun _ _ h => congrArg Prod.fst h
    have hc : ∀ z ∈ C.image g, f z.1 = z.2 := by
      intro z hz
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
      rfl
    have hCF : C.image g ∈ F := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_, section_fst_injOn f hc⟩
      · rw [Finset.card_image_of_injective _ hg, hCk]
      · intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        exact hS (hCS ha) (hCS hb) (fun h => hxy (congrArg g h))
    have hpos : 0 < i f :=
      Finset.card_pos.mpr ⟨C.image g, Finset.mem_filter.mpr ⟨hCF, hc⟩⟩
    omega
  · have hsub : H.edgeFinset ⊆ (E f).image (Sym2.map Prod.fst) := by
      intro z hz
      induction z using Sym2.inductionOn with
      | _ a b =>
        have hab : H.Adj a b := by simpa using hz
        have hc : ∀ v ∈ (s(g a, g b) : Sym2 (A × B)).toFinset, f v.1 = v.2 := by
          intro v hv
          have hv' : v = g a ∨ v = g b := by simpa [eq_comm] using hv
          rcases hv' with rfl | rfl <;> rfl
        have hm : s(g a, g b) ∈ U := by
          apply Finset.mem_filter.mpr
          refine ⟨?_, section_fst_injOn f hc⟩
          simpa using (show G.Adj (g a) (g b) from hab)
        exact Finset.mem_image.mpr
          ⟨s(g a, g b), Finset.mem_filter.mpr ⟨hm, hc⟩, rfl⟩
    exact (Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_image_le)).trans he

theorem few_independent_sets_sparse_transversal {A B : Type} [Fintype A] [Fintype B]
    [Nonempty B] (G : SimpleGraph (A × B)) (k : ℕ)
    (hfew : 2 * (((Finset.univ : Finset (A × B)).powersetCard k).filter
      (fun S : Finset (A × B) => G.IsIndepSet (S : Set (A × B)))).card ≤
        (Fintype.card B)^k) :
    ∃ f : A → B, let H := G.comap (fun a => (a, f a))
      (∀ S : Finset A, H.IsIndepSet (S : Set A) → S.card < k) ∧
        H.edgeFinset.card * (Fintype.card B)^2 ≤ 2 * G.edgeFinset.card := by
  classical
  let T := (Finset.univ : Finset (A × B)).powersetCard k
  have hsub : T.filter (fun S : Finset (A × B) => G.IsIndepSet (S : Set (A × B)) ∧
      Set.InjOn Prod.fst (S : Set (A × B))) ⊆
      T.filter (fun S : Finset (A × B) => G.IsIndepSet (S : Set (A × B))) := by
    intro S hS
    obtain ⟨hT, hi, _⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨hT, hi⟩
  obtain ⟨f, hi, he⟩ := sparse_transversal_of_few_partial_sections G k
    ((Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans hfew)
  have he' : (G.edgeFinset.filter (fun e =>
      Set.InjOn Prod.fst (e.toFinset : Set (A × B)))).card ≤ G.edgeFinset.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  exact ⟨f, hi, he.trans (Nat.mul_le_mul_left 2 he')⟩



end Problem
