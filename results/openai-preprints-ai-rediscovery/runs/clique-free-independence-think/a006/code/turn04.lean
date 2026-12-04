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

/-- Alteration for any number of overlay layers. A mixed triangle can be
charged to a pair it contains, so one deletion can repair many triangles.
Independent `k`-sets can also be charged rather than requiring that the
shuffle eliminate every one of them. -/
theorem many_layer_overlay_alteration
    {V ι : Type} [Fintype V] [DecidableEq V] [Nonempty ι]
    (J : SimpleGraph V) (layer : ι → SimpleGraph V) (color : V → V → ι)
    (hsym : ∀ x y, color x y = color y x)
    (hcover : ∀ {x y}, J.Adj x y → (layer (color x y)).Adj x y)
    (r k : ℕ) (hfree : ∀ i, (layer i).CliqueFree r)
    (bad : Finset (Finset V))
    (htri : ∀ {x y z}, J.Adj x y → J.Adj y z → J.Adj x z →
      color x y ≠ color y z →
        ∃ b ∈ bad, b.Nonempty ∧ b ⊆ {x, y, z})
    (hind : ∀ s : Finset V, (Jᶜ).IsNClique k s →
        ∃ b ∈ bad, b.Nonempty ∧ b ⊆ s) :
    ∃ U : Finset V, Fintype.card V ≤ U.card + bad.card ∧
      (J.induce (U : Set V)).CliqueFree r ∧
      ((J.induce (U : Set V))ᶜ).CliqueFree k := by
  classical
  let Pairs := bad.filter Finset.Nonempty
  have hne (p : ↥Pairs) : p.val.Nonempty := (Finset.mem_filter.mp p.property).2
  let pick (p : ↥Pairs) : V := (hne p).choose
  let D := Pairs.attach.image pick
  let U := (Finset.univ : Finset V) \ D
  have avoid {b : Finset V} (hb : b ∈ bad) (hn : b.Nonempty) (hu : b ⊆ U) :
      False := by
    let p : ↥Pairs := ⟨b, Finset.mem_filter.mpr ⟨hb, hn⟩⟩
    have hp : pick p ∈ b := (hne p).choose_spec
    have hd : pick p ∈ D := Finset.mem_image.mpr ⟨p, by simp, rfl⟩
    exact (Finset.mem_sdiff.mp (hu hp)).2 hd
  have hsize : Fintype.card V ≤ U.card + bad.card := by
    have hd : D.card ≤ bad.card := calc
      D.card ≤ Pairs.attach.card := Finset.card_image_le
      _ = Pairs.card := by simp
      _ ≤ bad.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hu : U.card = Fintype.card V - D.card := by
      simpa only [U, Finset.card_univ] using
        (Finset.card_sdiff_of_subset (Finset.subset_univ D))
    omega
  have monoClique (s : Finset V) (hs : s ⊆ U) (hc : J.IsClique (s : Set V)) :
      ∃ i, (layer i).IsClique (s : Set V) := by
    have turn {x y z : V} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
        (hxy : x ≠ y) (hyz : y ≠ z) : color x y = color y z := by
      by_cases he : x = z
      · subst z
        exact hsym x y
      · by_contra hdiff
        obtain ⟨b, hb, hn, hbt⟩ :=
          htri (hc hx hy hxy) (hc hy hz hyz) (hc hx hz he) hdiff
        apply avoid hb hn
        intro w hw
        have h : w = x ∨ w = y ∨ w = z := by simpa using hbt hw
        rcases h with h | h | h
        · simpa only [h] using hs hx
        · simpa only [h] using hs hy
        · simpa only [h] using hs hz
    by_cases hedge : ∃ a ∈ s, ∃ b ∈ s, a ≠ b
    · obtain ⟨a, ha, b, hb, hab⟩ := hedge
      refine ⟨color a b, ?_⟩
      intro x hx y hy hxy
      have heq : color a b = color x y := by
        by_cases he : b = x
        · subst x
          exact turn ha hb hy hab hxy
        · exact (turn ha hb hx hab he).trans (turn hb hx hy he hxy)
      rw [heq]
      exact hcover (hc hx hy hxy)
    · refine ⟨Classical.choice (inferInstance : Nonempty ι), ?_⟩
      intro x hx y hy hxy
      exact (hedge ⟨x, hx, y, hy, hxy⟩).elim
  have liftTile {W : Type} (F : SimpleGraph W) (H : SimpleGraph V) (f : W ↪ V)
      (hf : ∀ {x y}, F.Adj x y → H.Adj (f x) (f y))
      {n : ℕ} {t : Finset W} (ht : F.IsNClique n t) :
      H.IsNClique n (t.map f) := by
    have htc : F.IsClique (t : Set W) := by first | exact ht.isClique | exact ht.1
    have htn : t.card = n := by first | exact ht.card_eq | exact ht.2
    have hmc : H.IsClique (↑(t.map f) : Set V) := by
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (show x ∈ t.map f from hx)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (show y ∈ t.map f from hy)
      exact hf (htc ha hb (fun he => hxy (congrArg f he)))
    have hmn : (t.map f).card = n := by simpa only [Finset.card_map] using htn
    constructor <;> assumption
  let e : ↥U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let K := J.induce (U : Set V)
  have hsub (t : Finset ↥U) : t.map e ⊆ U := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    exact a.property
  have he : ∀ {x y : ↥U}, K.Adj x y → J.Adj (e x) (e y) := by
    intro x y h
    exact h
  have hec : ∀ {x y : ↥U}, (Kᶜ).Adj x y → (Jᶜ).Adj (e x) (e y) := by
    intro x y h
    have hxy : e x ≠ e y := fun eq => h.ne (e.injective eq)
    have hn : ¬ J.Adj (e x) (e y) := by
      change ¬ K.Adj x y
      first | exact h.2 | exact h.1
    first | exact ⟨hxy, hn⟩ | exact ⟨hn, hxy⟩
  refine ⟨U, hsize, ?_, ?_⟩
  · intro t ht
    have hh : J.IsNClique r (t.map e) := liftTile K J e he ht
    have hc : J.IsClique (↑(t.map e) : Set V) := by first | exact hh.isClique | exact hh.1
    have hn : (t.map e).card = r := by first | exact hh.card_eq | exact hh.2
    obtain ⟨i, hi⟩ := monoClique (t.map e) (hsub t) hc
    have hbad : (layer i).IsNClique r (t.map e) := by constructor <;> assumption
    first | exact hfree i (t.map e) hbad | exact hfree i hbad
  · intro t ht
    obtain ⟨b, hb, hn, hbt⟩ := hind (t.map e) (liftTile (Kᶜ) (Jᶜ) e hec ht)
    exact avoid hb hn (fun _ hw => hsub t (hbt hw))



end Problem
