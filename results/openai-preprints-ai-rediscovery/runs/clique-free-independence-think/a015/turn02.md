```lean
open scoped BigOperators Classical

private theorem trace_choose_upper (t k : ℕ) (ht : 0 < t) :
    (t * k).choose k ≤ (3 * t) ^ k := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hkt : k ≤ t * k := by
    simpa using Nat.mul_le_mul_right k (show 1 ≤ t from ht)
  let x : ℝ := (t : ℝ)⁻¹
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have he : (1 + x) ^ t ≤ (3 : ℝ) := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + x)
      (show 1 + x ≤ Real.exp x by linarith [Real.add_one_le_exp x]) t
    rw [← Real.exp_nat_mul, show (t : ℝ) * x = 1 from mul_inv_cancel₀ ht'.ne'] at h
    exact h.trans (le_of_lt Real.exp_one_lt_three)
  have hc : ((t * k).choose k : ℝ) * x ^ k ≤ (x + 1) ^ (t * k) := by
    rw [add_pow]
    have h := Finset.single_le_sum
      (s := Finset.range (t * k + 1))
      (f := fun j : ℕ => x ^ j * (1 : ℝ) ^ (t * k - j) * ((t * k).choose j : ℝ))
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkt))
    simpa only [one_pow, mul_one, mul_comm] using h
  have hpow : (x + 1) ^ (t * k) ≤ (3 : ℝ) ^ k := by
    rw [add_comm x 1, pow_mul]
    exact pow_le_pow_left₀ (by positivity) he k
  have hdiv : ((t * k).choose k : ℝ) / (t : ℝ) ^ k ≤ (3 : ℝ) ^ k := by
    simpa only [x, div_eq_mul_inv, inv_pow] using hc.trans hpow
  have h := (div_le_iff₀ (pow_pos ht' k)).mp hdiv
  rw [← mul_pow] at h
  exact_mod_cast h

private theorem trace_choose_lower (b k : ℕ) : b ^ k ≤ (b * k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      b ^ (k + 1) = b ^ k * b := pow_succ _ _
      _ ≤ (b * k).choose k * b.choose 1 := by
        simpa using Nat.mul_le_mul_right b ih
      _ ≤ (b * k + b).choose (k + 1) := by
        first
        | exact _root_.Problem.Problem.overlay_choose_product _ _ _ _
        | exact _root_.Problem.overlay_choose_product _ _ _ _
      _ = _ := by rw [Nat.mul_succ]

private theorem trace_incidence_sum {V J : Type*} (U : Finset V) (B : Finset J)
    (p : J → Finset V) (a m : ℕ) (ham : a ≤ m)
    (hb : ∀ j ∈ B, p j ∈ U.powersetCard a) :
    (∑ W ∈ U.powersetCard m, (B.filter (fun j => p j ⊆ W)).card) * U.card.choose a ≤
      (U.powersetCard m).card * (B.card * m.choose a) := by
  classical
  have col (j : J) (hj : j ∈ B) :
      ((U.powersetCard m).filter (fun W => p j ⊆ W)).card ≤
        (U.card - a).choose (m - a) := by
    obtain ⟨hpU, hpa⟩ := Finset.mem_powersetCard.mp (hb j hj)
    let T := (U.powersetCard m).filter (fun W => p j ⊆ W)
    let f := fun W : Finset V => W \ p j
    have hinj : Set.InjOn f (↑T : Set (Finset V)) := by
      intro W hW Z hZ heq
      have h₁ := (Finset.mem_filter.mp (show W ∈ T from hW)).2
      have h₂ := (Finset.mem_filter.mp (show Z ∈ T from hZ)).2
      ext v
      by_cases hv : v ∈ p j
      · exact iff_of_true (h₁ hv) (h₂ hv)
      · have hh : v ∈ f W ↔ v ∈ f Z := by rw [heq]
        simpa [f, hv] using hh
    have hsub : T.image f ⊆ (U \ p j).powersetCard (m - a) := by
      intro S hS
      obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨hW', hpW⟩ := Finset.mem_filter.mp (show W ∈ T from hW)
      obtain ⟨hWU, hWm⟩ := Finset.mem_powersetCard.mp hW'
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_, ?_⟩
      · intro v hv
        obtain ⟨hvW, hvp⟩ := Finset.mem_sdiff.mp hv
        exact Finset.mem_sdiff.mpr ⟨hWU hvW, hvp⟩
      · simp only [f, Finset.card_sdiff_of_subset hpW, hWm, hpa]
    calc
      T.card = (T.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((U \ p j).powersetCard (m - a)).card := Finset.card_le_card hsub
      _ = _ := by rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hpU, hpa]
  have htranspose :
      (∑ W ∈ U.powersetCard m, (B.filter (fun j => p j ⊆ W)).card) =
      ∑ j ∈ B, ((U.powersetCard m).filter (fun W => p j ⊆ W)).card := by
    calc
      _ = ∑ W ∈ U.powersetCard m, ∑ j ∈ B, if p j ⊆ W then (1 : ℕ) else 0 := by
        simp
      _ = ∑ j ∈ B, ∑ W ∈ U.powersetCard m, if p j ⊆ W then (1 : ℕ) else 0 :=
        Finset.sum_comm
      _ = _ := by simp
  have hbin : U.card.choose m * m.choose a =
      U.card.choose a * (U.card - a).choose (m - a) := by
    first
    | exact Nat.choose_mul _ _ _ ham
    | exact Nat.choose_mul _ ham
    | exact Nat.choose_mul ham
    | exact?
  rw [htranspose]
  calc
    _ ≤ (∑ _j ∈ B, (U.card - a).choose (m - a)) * U.card.choose a :=
      Nat.mul_le_mul_right _ (Finset.sum_le_sum col)
    _ = B.card * (U.card.choose a * (U.card - a).choose (m - a)) := by
      simp [nsmul_eq_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = _ := by rw [← hbin, Finset.card_powersetCard]; ring

theorem square_count_induced_witness {V : Type} [Fintype V] (G : SimpleGraph V)
    (k t : ℕ) (hk : 0 < k) (ht : 2 ≤ t)
    (hsize : (6 * t) ^ 2 * k ≤ Fintype.card V)
    (hfew : (((Finset.univ : Finset V).powersetCard k).filter
      (fun S : Finset V => G.IsIndepSet (S : Set V))).card ^ 2 ≤ (Fintype.card V).choose k) :
    ∃ W : Finset V, W.card = t * k ∧
      (∀ S : Finset V, S ⊆ W → G.IsIndepSet (S : Set V) → S.card < k) ∧
      (G.edgeFinset.filter (fun z => z.toFinset ⊆ W)).card * (Fintype.card V).choose 2 ≤
        2 * G.edgeFinset.card * (t * k).choose 2 := by
  classical
  let n := Fintype.card V
  let m := t * k
  let U : Finset V := Finset.univ
  let T := U.powersetCard m
  let F : Finset (Finset V) :=
    (U.powersetCard k).filter (fun S : Finset V => G.IsIndepSet (S : Set V))
  let i := fun W : Finset V => (F.filter (fun S => S ⊆ W)).card
  let e := fun W : Finset V => (G.edgeFinset.filter (fun z => z.toFinset ⊆ W)).card
  let A := G.edgeFinset.card * m.choose 2
  have hkm : k ≤ m := by
    simpa [m] using Nat.mul_le_mul_right k (show 1 ≤ t by omega)
  have h2m : 2 ≤ m := by
    dsimp [m]
    have h := Nat.mul_le_mul_left t (show 1 ≤ k from hk)
    omega
  have htbase : t ≤ (6 * t) ^ 2 := by
    nlinarith [Nat.mul_le_mul_left t (show 1 ≤ t by omega)]
  have hmn : m ≤ n := (Nat.mul_le_mul_right k htbase).trans hsize
  have hT : 0 < T.card := by
    simpa only [T, U, Finset.card_powersetCard, Finset.card_univ, n] using
      Nat.choose_pos hmn
  have hscale : (2 * m.choose k) ^ 2 ≤ n.choose k := by
    have htwo : 2 ≤ (2 : ℕ) ^ k := by
      cases k with
      | zero => omega
      | succ j =>
        rw [pow_succ]
        have hj : 0 < (2 : ℕ) ^ j := by positivity
        omega
    have hh : 2 * m.choose k ≤ (6 * t) ^ k := calc
      _ ≤ 2 ^ k * (3 * t) ^ k :=
        Nat.mul_le_mul htwo (trace_choose_upper t k (by omega))
      _ = _ := by rw [← mul_pow]; congr 1 <;> ring
    calc
      _ ≤ ((6 * t) ^ k) ^ 2 := pow_le_pow_left' hh 2
      _ = ((6 * t) ^ 2) ^ k := by simp only [← pow_mul, Nat.mul_comm k 2]
      _ ≤ ((6 * t) ^ 2 * k).choose k := trace_choose_lower _ _
      _ ≤ _ := by first | exact Nat.choose_le_choose k hsize | exact?
  have hsmall : F.card * (2 * m.choose k) ≤ n.choose k := by
    rcases le_total F.card (2 * m.choose k) with h | h
    · exact (Nat.mul_le_mul_right _ h).trans (by simpa only [pow_two] using hscale)
    · exact (Nat.mul_le_mul_left _ h).trans (by simpa only [pow_two, F, U, n] using hfew)
  have hI : (∑ W ∈ T, i W) * n.choose k ≤ T.card * (F.card * m.choose k) := by
    simpa only [T, i, U, n, id_eq, Finset.card_univ] using
      trace_incidence_sum U F id k m hkm (fun S hS => (Finset.mem_filter.mp hS).1)
  have hedge (z : Sym2 V) (hz : z ∈ G.edgeFinset) : z.toFinset ∈ U.powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    first
    | exact?
    | induction z using Sym2.inductionOn with
      | _ x y =>
        have hxy : G.Adj x y := by simpa using hz
        have hn : x ≠ y := hxy.ne
        calc
          _ = ({x, y} : Finset V).card := by
            apply congrArg Finset.card
            ext v
            first
            | simpa [eq_comm]
            | simpa [Sym2.mem_iff, eq_comm]
            | exact?
          _ = 2 := by simp [hn]
  have hE : (∑ W ∈ T, e W) * n.choose 2 ≤ T.card * A := by
    simpa only [T, e, A, U, n, Finset.card_univ] using
      trace_incidence_sum U G.edgeFinset (fun z => z.toFinset) 2 m h2m hedge
  have hhalf : 2 * (∑ W ∈ T, i W) ≤ T.card := by
    by_contra! hh
    have h₁ := Nat.mul_lt_mul_of_pos_right hh (Nat.choose_pos (hkm.trans hmn))
    have h₂ := Nat.mul_le_mul_left 2 hI
    have h₃ := Nat.mul_le_mul_left T.card hsmall
    nlinarith only [h₁, h₂, h₃]
  have hex : ∃ W ∈ T, i W = 0 ∧ e W * n.choose 2 ≤ 2 * A := by
    by_contra hn
    have hall (W : Finset V) (hw : W ∈ T) :
        2 * A + 1 ≤ (2 * A + 1) * i W + e W * n.choose 2 := by
      by_cases hz : i W = 0
      · have hbad : ¬ e W * n.choose 2 ≤ 2 * A := fun h => hn ⟨W, hw, hz, h⟩
        omega
      · have h := Nat.mul_le_mul_left (2 * A + 1) (show 1 ≤ i W by omega)
        simp only [mul_one] at h
        omega
    have hsum := Finset.sum_le_sum hall
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul] at hsum
    have hmul := Nat.mul_le_mul_right (2 * A + 1) hhalf
    nlinarith only [hsum, hmul, hE, hT]
  obtain ⟨W, hw, hi, he⟩ := hex
  refine ⟨W, (Finset.mem_powersetCard.mp hw).2, ?_, ?_⟩
  · intro S hSW hs
    by_contra! hSk
    obtain ⟨B, hBS, hBk⟩ := Finset.exists_subset_card_eq hSk
    have hb : G.IsIndepSet (B : Set V) := by
      intro x hx y hy hxy
      exact hs (hBS hx) (hBS hy) hxy
    have hBF : B ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBk⟩, hb⟩
    have hpos : 0 < i W := Finset.card_pos.mpr
      ⟨B, Finset.mem_filter.mpr ⟨hBF, fun _ hx => hSW (hBS hx)⟩⟩
    omega
  · simpa only [e, n, A, m, Nat.mul_assoc] using he
```
