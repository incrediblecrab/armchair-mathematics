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

open scoped BigOperators in
set_option maxHeartbeats 2000000 in
/-- In an available neighborhood `A`, let `L` consist of the vertices with
fewer than `t` neighbors among the blockers `B`. If `Z` and `Z_L` count the
independent sets of `A` and `L`, respectively, then for a uniform independent
set `I` of `A` we have `(E z^|I \ L|)^2 ≤ Z_L / Z`. Thus a neighborhood
with large `log Z` but small mean independent-set size must retain nearly
all its log-count on the low-overlap vertices, for bounded `K`. -/
theorem low_overlap_partition_bound
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.CliqueFree 4)
    (x : V) (A B : Finset V) (hB : B.Nonempty)
    (hA : ∀ v ∈ A, G.Adj x v) (hBx : ∀ w ∈ B, G.Adj x w)
    (t K : ℕ) (ht : 0 < t) (hk : B.card ≤ K * t)
    (z : ℝ) (hz : 0 ≤ z) (hsmall : (1 + z) ^ (2 * K) ≤ 2) :
    let F := fun U : Finset V => U.powerset.filter
      (fun s => ∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b)
    let L := A.filter (fun v => (B.filter (G.Adj v)).card < t)
    (∑ s ∈ F A, z ^ (s \ L).card) ^ 2 ≤
      ((F L).card : ℝ) * ((F A).card : ℝ) := by
  classical
  intro F L
  have memF {U s : Finset V} :
      s ∈ F U ↔ s ⊆ U ∧ ∀ a ∈ s, ∀ b ∈ s, ¬ G.Adj a b := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
  have link {w a b : V} (hxw : G.Adj x w) (hxa : G.Adj x a)
      (hxb : G.Adj x b) (hwa : G.Adj w a) (hwb : G.Adj w b) :
      ¬ G.Adj a b := by
    intro hab
    apply hG ({x, w, a, b} : Finset V)
    constructor
    · intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl | rfl <;>
        rcases hj with rfl | rfl | rfl | rfl <;>
        first | exact False.elim (hij rfl) | assumption | exact G.symm (by assumption)
    · simp [hxw.ne, hxa.ne, hxb.ne, hwa.ne, hwb.ne, hab.ne]
  have count (U : Finset V) (p : V → Prop) [DecidablePred p] :
      (U.filter p).card = ∑ v ∈ U, if p v then 1 else 0 := by
    calc
      _ = ∑ _v ∈ U.filter p, (1 : ℕ) := by simp
      _ = _ := by rw [Finset.sum_filter]
  have binom (U : Finset V) :
      ∑ s ∈ U.powerset, z ^ s.card = (1 + z) ^ U.card := by
    first
    | simpa [add_comm] using
        (Finset.prod_one_add (s := U) (f := fun _ : V => z)).symm
    | simpa [add_comm] using
        (Finset.prod_add (fun _ : V => z) (fun _ : V => (1 : ℝ)) U).symm
    | simpa [add_comm] using
        (Finset.prod_add U (fun _ : V => z) (fun _ : V => (1 : ℝ))).symm
  have local_bound (U : Finset V) (hU : U ⊆ A \ L) :
      (∑ s ∈ F U, z ^ s.card) ^ 2 ≤ ((F U).card : ℝ) := by
    obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image B
      (fun y => (U.filter (G.Adj y)).card) hB
    let C := U.filter (G.Adj w)
    have hct : U.card * t ≤ (K * C.card) * t := calc
      _ = ∑ _v ∈ U, t := by simp [nsmul_eq_mul]
      _ ≤ ∑ v ∈ U, (B.filter (G.Adj v)).card := by
        apply Finset.sum_le_sum
        intro v hv
        obtain ⟨hva, hvl⟩ := Finset.mem_sdiff.mp (hU hv)
        exact Nat.le_of_not_gt (fun h => hvl (Finset.mem_filter.mpr ⟨hva, h⟩))
      _ = ∑ y ∈ B, (U.filter (G.Adj y)).card := by
        simp_rw [count]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y hy
        apply Finset.sum_congr rfl
        intro v hv
        have h : G.Adj v y ↔ G.Adj y v := ⟨fun e => e.symm, fun e => e.symm⟩
        simp only [h]
      _ ≤ ∑ _y ∈ B, C.card := Finset.sum_le_sum (fun y hy => hmax y hy)
      _ = B.card * C.card := by simp [nsmul_eq_mul]
      _ ≤ (K * t) * C.card := Nat.mul_le_mul_right _ hk
      _ = _ := by ring
    have hsize : U.card ≤ K * C.card := by
      by_contra! h
      exact (not_lt_of_ge hct) (Nat.mul_lt_mul_of_pos_right h ht)
    have hind : C.powerset ⊆ F U := by
      intro s hs
      have hsc := Finset.mem_powerset.mp hs
      have ha {v : V} (hv : v ∈ s) : v ∈ U ∧ G.Adj w v :=
        Finset.mem_filter.mp (hsc hv)
      apply memF.mpr
      refine ⟨fun _ hv => (ha hv).1, ?_⟩
      intro a has b hbs
      exact link (hBx w hw)
        (hA a (Finset.mem_sdiff.mp (hU (ha has).1)).1)
        (hA b (Finset.mem_sdiff.mp (hU (ha hbs).1)).1)
        (ha has).2 (ha hbs).2
    have hn : (2 : ℕ) ^ C.card ≤ (F U).card := by
      simpa only [Finset.card_powerset] using Finset.card_le_card hind
    have hwt : (∑ s ∈ F U, z ^ s.card) ≤ (1 + z) ^ U.card := by
      rw [← binom]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (show F U ⊆ U.powerset from Finset.filter_subset _ _)
        (fun s _ _ => pow_nonneg hz _)
    calc
      _ ≤ ((1 + z) ^ U.card) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => pow_nonneg hz _)) hwt _
      _ = (1 + z) ^ (U.card * 2) := (pow_mul _ _ _).symm
      _ ≤ (1 + z) ^ ((2 * K) * C.card) := by
        apply pow_le_pow_right₀ (by linarith : 1 ≤ 1 + z)
        calc
          _ ≤ (K * C.card) * 2 := Nat.mul_le_mul_right _ hsize
          _ = _ := by ring
      _ = ((1 + z) ^ (2 * K)) ^ C.card := pow_mul _ _ _
      _ ≤ (2 : ℝ) ^ C.card := pow_le_pow_left₀ (by positivity) hsmall _
      _ ≤ _ := by exact_mod_cast hn
  let E := fun J : Finset V => (F A).filter (fun s => s ∩ L = J)
  let g := fun J : Finset V => ∑ s ∈ E J, z ^ (s \ L).card
  have fiber (J : Finset V) (hj : J ∈ F L) :
      (g J) ^ 2 ≤ ((E J).card : ℝ) := by
    let H := (A \ L).filter (fun v => ∀ j ∈ J, ¬ G.Adj v j)
    have hH : H ⊆ A \ L := Finset.filter_subset _ _
    have jl := (memF.mp hj).1
    have la : L ⊆ A := Finset.filter_subset _ _
    have diff (T : Finset V) (hT : T ∈ F H) : (T ∪ J) \ L = T := by
      ext v
      have h₁ : v ∈ T → v ∉ L := fun h =>
        (Finset.mem_sdiff.mp (hH ((memF.mp hT).1 h))).2
      have h₂ : v ∈ J → v ∈ L := fun h => jl h
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    have image_eq : E J = (F H).image (fun T => T ∪ J) := by
      ext s
      simp only [E, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hs, he⟩
        have hjs : J ⊆ s := by
          rw [← he]
          exact fun _ h => (Finset.mem_inter.mp h).1
        refine ⟨s \ L, memF.mpr ⟨?_, ?_⟩, ?_⟩
        · intro v hv
          obtain ⟨hvs, hvl⟩ := Finset.mem_sdiff.mp hv
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨(memF.mp hs).1 hvs, hvl⟩,
              fun j h => (memF.mp hs).2 v hvs j (hjs h)⟩
        · intro a ha b hb
          exact (memF.mp hs).2 a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1
        · rw [← he]
          ext v
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
          tauto
      · rintro ⟨T, hT, rfl⟩
        have th := (memF.mp hT).1
        constructor
        · apply memF.mpr
          constructor
          · intro v hv
            rcases Finset.mem_union.mp hv with h | h
            · exact (Finset.mem_sdiff.mp (hH (th h))).1
            · exact la (jl h)
          · intro a ha b hb
            rcases Finset.mem_union.mp ha with ha | ha <;>
              rcases Finset.mem_union.mp hb with hb | hb
            · exact (memF.mp hT).2 a ha b hb
            · exact (Finset.mem_filter.mp (th ha)).2 b hb
            · exact fun e => (Finset.mem_filter.mp (th hb)).2 a ha e.symm
            · exact (memF.mp hj).2 a ha b hb
        · ext v
          have h₁ : v ∈ T → v ∉ L := fun h => (Finset.mem_sdiff.mp (hH (th h))).2
          have h₂ : v ∈ J → v ∈ L := fun h => jl h
          simp only [Finset.mem_inter, Finset.mem_union]
          tauto
    have sums (f : Finset V → ℝ) :
        ∑ s ∈ E J, f s = ∑ T ∈ F H, f (T ∪ J) := by
      rw [image_eq, Finset.sum_image]
      intro T hT U hU he
      simpa only [diff T hT, diff U hU] using congrArg (fun s : Finset V => s \ L) he
    have cards : ((E J).card : ℝ) = ((F H).card : ℝ) := by
      simpa using sums (fun _ => (1 : ℝ))
    have weights : g J = ∑ T ∈ F H, z ^ T.card := by
      change (∑ s ∈ E J, z ^ (s \ L).card) = _
      rw [sums]
      exact Finset.sum_congr rfl (fun T hT => by rw [diff T hT])
    rw [weights, cards]
    exact local_bound H hH
  have group_sum (f : Finset V → ℝ) :
      ∑ J ∈ F L, ∑ s ∈ E J, f s = ∑ s ∈ F A, f s := by
    simp only [E, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    have hm : s ∩ L ∈ F L := memF.mpr
      ⟨fun _ h => (Finset.mem_inter.mp h).2, fun a ha b hb =>
        (memF.mp hs).2 a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1⟩
    simp [hm]
  have total : ∑ J ∈ F L, ((E J).card : ℝ) = ((F A).card : ℝ) := by
    simpa using group_sum (fun _ => (1 : ℝ))
  calc
    _ = (∑ J ∈ F L, g J) ^ 2 := by
      rw [show ∑ J ∈ F L, g J = ∑ s ∈ F A, z ^ (s \ L).card from
        group_sum (fun s => z ^ (s \ L).card)]
    _ ≤ ((F L).card : ℝ) * ∑ J ∈ F L, (g J) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (F L) (fun _ => (1 : ℝ)) g
    _ ≤ ((F L).card : ℝ) * ∑ J ∈ F L, ((E J).card : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fiber) (by positivity)
    _ = _ := by rw [total]



end Problem
