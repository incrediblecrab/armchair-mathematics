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

set_option maxHeartbeats 2000000 in
theorem occupancy_of_neighborhood_entropy {V : Type} (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) (r k D : ℝ)
    (hr : 0 < r) (hk : 0 < k)
    (hD : k * (1 + Real.exp
      (2 + 2*k*r * Real.log (1 + 2*k*r / Real.log 2))) ≤ D)
    (hent : ∀ v ∈ U, ∀ W : Finset V, W ⊆ U → (∀ w ∈ W, G.Adj v w) →
      ∀ F : Finset (Finset V),
        (∀ s : Finset V, s ∈ F ↔
          s ⊆ W ∧ (s : Set V).Pairwise (fun x y => ¬ G.Adj x y)) →
        (F.card : ℝ) * (Real.log (F.card : ℝ) - 1) ≤
          (∑ s ∈ F, (s.card : ℝ)) * r *
            Real.log (1 + Real.log (F.card : ℝ) / Real.log 2))
    (A : Finset (Finset V))
    (hA : ∀ s : Finset V, s ∈ A ↔
      s ⊆ U ∧ (s : Set V).Pairwise (fun x y => ¬ G.Adj x y)) :
    (A.card : ℝ) * k * (U.card : ℝ) ≤
      ∑ I ∈ A, ∑ x ∈ I, (D + ((U.filter (G.Adj x)).card : ℝ)) := by
  classical
  let ind (s : Finset V) := (s : Set V).Pairwise (fun x y => ¬ G.Adj x y)
  let fam (S : Finset V) := S.powerset.filter ind
  have memFam (S I : Finset V) : I ∈ fam S ↔ I ⊆ S ∧ ind I := by
    simp only [fam, Finset.mem_filter, Finset.mem_powerset]
  have subInd {I J : Finset V} (hi : ind I) (hj : J ⊆ I) : ind J := by
    intro x hx y hy hxy
    exact hi (hj hx) (hj hy) hxy
  have emptyInd : ind ∅ := by simp [ind, Set.Pairwise]
  have fam0 : fam (∅ : Finset V) = {∅} := by
    ext I
    rw [memFam, Finset.mem_singleton]
    constructor
    · intro h
      exact Finset.Subset.antisymm h.1 (Finset.empty_subset _)
    · rintro rfl
      exact ⟨Finset.empty_subset _, emptyInd⟩

  -- A neighborhood with mean independent-set size below k has bounded partition function.
  have localBound (v : V) (hv : v ∈ U) (W : Finset V) (hWU : W ⊆ U)
      (hw : ∀ w ∈ W, G.Adj v w) :
      k * (1 + ((fam W).card : ℝ)) ≤ D + ∑ s ∈ fam W, (s.card : ℝ) := by
    let Z : ℝ := (fam W).card
    let M : ℝ := ∑ s ∈ fam W, (s.card : ℝ)
    let y := Real.log Z
    let c := Real.log 2
    let a := 2*k*r
    let T := 1 + a/c
    change k * (1 + Z) ≤ D + M
    have hzN : 1 ≤ (fam W).card :=
      Finset.card_pos.mpr ⟨∅, (memFam _ _).2 ⟨Finset.empty_subset _, emptyInd⟩⟩
    have hz1 : 1 ≤ Z := by
      change (1 : ℝ) ≤ ((fam W).card : ℝ)
      exact_mod_cast hzN
    have hz : 0 < Z := lt_of_lt_of_le zero_lt_one hz1
    have hy : 0 ≤ y := Real.log_nonneg hz1
    have hc : 0 < c := Real.log_pos (by norm_num)
    have ha : 0 < a := by dsimp only [a]; positivity
    have ht : 0 < T := by dsimp only [T]; positivity
    have hM : 0 ≤ M := Finset.sum_nonneg (fun s _ => Nat.cast_nonneg s.card)
    have hd : k * (1 + Real.exp (2 + a * Real.log T)) ≤ D := hD
    by_cases hbig : k*Z ≤ M
    · nlinarith only [hd, hbig, mul_nonneg hk.le (Real.exp_pos (2 + a * Real.log T)).le]
    have hL : 0 ≤ Real.log (1+y/c) := Real.log_nonneg (by
      linarith only [div_nonneg hy hc.le])
    have he : Z * (y-1) ≤ M*r*Real.log (1+y/c) :=
      hent v hv W hWU hw (fam W) (memFam W)
    have he' : y-1 ≤ k*r*Real.log (1+y/c) := by
      have aux : Z * (y-1) ≤ Z * (k*r*Real.log (1+y/c)) := calc
        _ ≤ M*r*Real.log (1+y/c) := he
        _ = M * (r*Real.log (1+y/c)) := by ring
        _ ≤ (k*Z) * (r*Real.log (1+y/c)) :=
          mul_le_mul_of_nonneg_right (lt_of_not_ge hbig).le (mul_nonneg hr.le hL)
        _ = _ := by ring
      by_contra! h
      exact (not_lt_of_ge aux) (mul_lt_mul_of_pos_left h hz)
    have hmajor : 1+y/c ≤ T * (1+y/a) := by
      have heq : (a/c)*(y/a) = y/c := by field_simp [ha.ne', hc.ne'] <;> ring
      dsimp only [T]
      nlinarith only [heq, div_nonneg hy ha.le, div_nonneg ha.le hc.le]
    have hlog : Real.log (1+y/c) ≤ Real.log T + y/a := by
      have hx : 1+y/a ≤ Real.exp (y/a) := by linarith only [Real.add_one_le_exp (y/a)]
      calc
        _ ≤ Real.log (T * Real.exp (y/a)) :=
          Real.log_le_log (by linarith only [div_nonneg hy hc.le])
            (hmajor.trans (mul_le_mul_of_nonneg_left hx ht.le))
        _ = _ := by rw [Real.log_mul ht.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hhalf : (k*r)*(y/a) = y/2 := by
      dsimp only [a]
      field_simp [hk.ne', hr.ne'] <;> ring
    have hyl : y ≤ 2 + a*Real.log T := by
      change y ≤ 2 + (2*k*r)*Real.log T
      nlinarith only [he', hhalf, mul_le_mul_of_nonneg_left hlog (mul_nonneg hk.le hr.le)]
    have hZ : Z ≤ Real.exp (2+a*Real.log T) := calc
      Z = Real.exp y := (Real.exp_log hz).symm
      _ ≤ _ := Real.exp_le_exp.mpr hyl
    exact (mul_le_mul_of_nonneg_left (add_le_add_right hZ 1) hk.le).trans
      (hd.trans (by linarith only [hM]))

  let rem (S : Finset V) (u : V) := (S.erase u).filter (fun x => ¬ G.Adj u x)
  have missing {S : Finset V} {u : V} {I : Finset V} (hI : I ∈ fam (rem S u)) :
      u ∉ I := by
    intro hu
    have h := ((memFam _ _).1 hI).1 hu
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have split (S : Finset V) (u : V) (hu : u ∈ S) (f : Finset V → ℝ) :
      (∑ I ∈ fam S, f I) =
        (∑ I ∈ fam (S.erase u), f I) + ∑ I ∈ fam (rem S u), f (insert u I) := by
    let B := fam (rem S u)
    let C := fam (S.erase u)
    have hset : fam S = C ∪ B.image (fun I => insert u I) := by
      ext I
      constructor
      · intro hI
        obtain ⟨his, hi⟩ := (memFam S I).1 hI
        by_cases h : u ∈ I
        · apply Finset.mem_union.mpr
          right
          refine Finset.mem_image.mpr ⟨I.erase u, (memFam _ _).2
            ⟨?_, subInd hi (Finset.erase_subset _ _)⟩, Finset.insert_erase h⟩
          intro x hx
          obtain ⟨hxu, hxi⟩ := Finset.mem_erase.mp hx
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hxu, his hxi⟩, hi h hxi (Ne.symm hxu)⟩
        · apply Finset.mem_union.mpr
          left
          refine (memFam _ _).2 ⟨?_, hi⟩
          intro x hx
          exact Finset.mem_erase.mpr ⟨fun e => h (e ▸ hx), his hx⟩
      · intro hI
        rcases Finset.mem_union.mp hI with hI | hI
        · obtain ⟨hs, hi⟩ := (memFam (S.erase u) I).1 hI
          exact (memFam S I).2 ⟨hs.trans (Finset.erase_subset _ _), hi⟩
        · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hI
          obtain ⟨hs, hi⟩ := (memFam (rem S u) J).1 hJ
          refine (memFam S _).2 ⟨?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hu
            · exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hs hx)).1).2
          · intro x hx y hy hxy
            change x ∈ insert u J at hx
            change y ∈ insert u J at hy
            by_cases ex : x = u
            · have hyJ := (Finset.mem_insert.mp hy).resolve_left
                (fun ey => hxy (ex.trans ey.symm))
              subst x
              exact (Finset.mem_filter.mp (hs hyJ)).2
            · have hxJ := (Finset.mem_insert.mp hx).resolve_left ex
              by_cases ey : y = u
              · subst y
                exact fun h => (Finset.mem_filter.mp (hs hxJ)).2 (G.adj_symm h)
              · exact hi hxJ ((Finset.mem_insert.mp hy).resolve_left ey) hxy
    have hd : Disjoint C (B.image (fun I => insert u I)) := by
      apply Finset.disjoint_left.mpr
      intro I hc hb
      obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hb
      have h := ((memFam (S.erase u) _).1 hc).1 (Finset.mem_insert_self u J)
      exact (Finset.mem_erase.mp h).1 rfl
    have hinj : Set.InjOn (fun I : Finset V => insert u I) (B : Set (Finset V)) := by
      intro I hi J hj e
      have he := congrArg (fun s : Finset V => s.erase u) e
      simpa [missing (S := S) (u := u) hi, missing (S := S) (u := u) hj] using he
    rw [hset, Finset.sum_union hd, Finset.sum_image hinj]

  let wt (v x : V) : ℝ := (if v = x then D else 0) + (if G.Adj x v then 1 else 0)
  let score (v : V) (I : Finset V) := (∑ x ∈ I, wt v x) - k
  -- Conditioning on a nonneighbor leaves the vertex score unchanged in both branches.
  have localSum (v : V) (hv : v ∈ U) : ∀ n : ℕ, ∀ S : Finset V,
      S.card ≤ n → S ⊆ U → v ∈ S → 0 ≤ ∑ I ∈ fam S, score v I := by
    intro n
    induction n with
    | zero =>
      intro S hn _ hvS
      have := Finset.card_pos.mpr ⟨v, hvS⟩
      omega
    | succ n ih =>
      intro S hn hSU hvS
      by_cases hout : ∃ u ∈ S, u ≠ v ∧ ¬ G.Adj v u
      · obtain ⟨u, hu, huv, hna⟩ := hout
        have hvE : v ∈ S.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hvS⟩
        have hnu : ¬ G.Adj u v := fun h => hna (G.adj_symm h)
        have hvR : v ∈ rem S u := Finset.mem_filter.mpr ⟨hvE, hnu⟩
        have hnE : (S.erase u).card ≤ n := by rw [Finset.card_erase_of_mem hu]; omega
        have hRE : rem S u ⊆ S.erase u := Finset.filter_subset _ _
        have hEU : S.erase u ⊆ U := (Finset.erase_subset _ _).trans hSU
        have h₁ := ih _ hnE hEU hvE
        have h₂ := ih _ ((Finset.card_le_card hRE).trans hnE) (hRE.trans hEU) hvR
        have he (I : Finset V) (hI : I ∈ fam (rem S u)) :
            score v (insert u I) = score v I := by
          simp [score, Finset.sum_insert (missing hI), wt, Ne.symm huv, hnu]
        rw [split S u hu (score v), Finset.sum_congr rfl he]
        exact add_nonneg h₁ h₂
      · have hopen (x : V) (hx : x ∈ S.erase v) : G.Adj v x := by
          obtain ⟨hne, hS⟩ := Finset.mem_erase.mp hx
          by_contra h
          exact hout ⟨x, hS, hne, h⟩
        have hrem : rem S v = ∅ := by
          ext x
          constructor
          · intro h
            have hx := Finset.mem_filter.mp h
            exact (hx.2 (hopen x hx.1)).elim
          · intro h
            simp at h
        have he (I : Finset V) (hI : I ∈ fam (S.erase v)) :
            score v I = (I.card : ℝ) - k := by
          have hw (x : V) (hx : x ∈ I) : wt v x = 1 := by
            have hmem := ((memFam _ _).1 hI).1 hx
            have hne := (Finset.mem_erase.mp hmem).1
            simp [wt, Ne.symm hne, G.adj_symm (hopen x hmem)]
          dsimp only [score]
          rw [Finset.sum_congr rfl hw]
          simp
        have hl := localBound v hv _ ((Finset.erase_subset _ _).trans hSU) hopen
        rw [split S v hvS (score v), hrem, fam0, Finset.sum_singleton,
          Finset.sum_congr rfl he, Finset.sum_sub_distrib]
        have hvv : score v (insert v ∅) = D-k := by simp [score, wt]
        rw [hvv]
        simp only [Finset.sum_const, nsmul_eq_mul]
        linarith only [hl]

  have hcol (x : V) (hx : x ∈ U) :
      (∑ v ∈ U, wt v x) = D + ((U.filter (G.Adj x)).card : ℝ) := by
    have he : (∑ v ∈ U, if G.Adj x v then (1 : ℝ) else 0) =
        ((U.filter (G.Adj x)).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp
    simp only [wt, Finset.sum_add_distrib, he]
    simp [hx]
  have htot : 0 ≤ ∑ v ∈ U, ∑ I ∈ fam U, score v I :=
    Finset.sum_nonneg (fun v hv => localSum v hv U.card U le_rfl (fun _ h => h) hv)
  rw [Finset.sum_comm] at htot
  have hrewrite (I : Finset V) (hI : I ∈ fam U) :
      (∑ v ∈ U, score v I) =
        (∑ x ∈ I, (D + ((U.filter (G.Adj x)).card : ℝ))) - (U.card : ℝ)*k := by
    simp only [score, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl
      (fun x (hx : x ∈ I) => hcol x (((memFam U I).1 hI).1 hx))]
  have hAeq : A = fam U := by
    ext I
    exact (hA I).trans (memFam U I).symm
  rw [hAeq]
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_sub_distrib] at htot
  simp only [Finset.sum_const, nsmul_eq_mul] at htot
  linarith only [htot]



end Problem
