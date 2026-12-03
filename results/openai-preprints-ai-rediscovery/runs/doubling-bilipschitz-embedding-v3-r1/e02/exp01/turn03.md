```lean
namespace ClusterLayers

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]

structure Split (S : Finset X) (D : ℝ) (E : Type*) [NormedAddCommGroup E] where
  cell : X → Finset X
  rep : X → X
  chart : X → E
  sub : ∀ x ∈ S, cell x ⊆ S
  proper : ∀ x ∈ S, cell x ≠ S
  own : ∀ x ∈ S, x ∈ cell x
  mark : ∀ x ∈ S, rep x ∈ cell x
  same : ∀ x ∈ S, ∀ y ∈ S, cell x = cell y → rep x = rep y
  spread : ∀ x ∈ S, ∀ y ∈ S, cell x ≠ cell y →
    ∀ u ∈ cell x, ∀ v ∈ cell x, 4 * dist u v ≤ dist (rep x) (rep y)
  chart_bounds : ∀ x ∈ S, ∀ y ∈ S,
    dist (rep x) (rep y) ≤ dist (chart (rep x)) (chart (rep y)) ∧
    dist (chart (rep x)) (chart (rep y)) ≤ D * dist (rep x) (rep y)

structure Bounds (S : Finset X) (D : ℝ) (f : ℕ → X → E) : Prop where
  size : ∀ x ∈ S, ∀ L : ℝ, (∀ u ∈ S, ∀ v ∈ S, dist u v ≤ L) →
    ∀ j, ‖f j x‖ ≤ D * L * (1/4 : ℝ)^j
  first_split : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ∃ t < S.card, ∃ R : ℝ,
      R/2 ≤ dist x y ∧ dist x y ≤ 3*R/2 ∧
      (∀ i < t, f i x = f i y) ∧
      R ≤ dist (f t x) (f t y) ∧ dist (f t x) (f t y) ≤ D*R ∧
      ∀ j : ℕ, dist (f (t+1+j) x) (f (t+1+j) y) ≤
        2*D*R*(1/4 : ℝ)^(j+1)

theorem build {Ω : Finset X} {D : ℝ} (hD : 0 ≤ D)
    (hs : ∀ A : Finset X, A ⊆ Ω → 1 < A.card → Nonempty (Split A D E)) :
    ∃ f : ℕ → X → E, Bounds Ω D f := by
  classical
  suffices all : ∀ n : ℕ, ∀ S : Finset X, S.card = n → S ⊆ Ω →
      ∃ f : ℕ → X → E, Bounds S D f by
    exact all _ Ω rfl le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hn hS
    by_cases large : 1 < S.card
    · obtain ⟨p⟩ := hs S hS large
      obtain ⟨o, ho⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have recData (C : Finset X) : ∃ f : ℕ → X → E,
          (C.card < n ∧ C ⊆ Ω) → Bounds C D f := by
        by_cases H : C.card < n ∧ C ⊆ Ω
        · obtain ⟨f, hf⟩ := ih C.card H.1 C rfl H.2
          exact ⟨f, fun _ => hf⟩
        · exact ⟨fun _ _ => 0, fun h => (H h).elim⟩
      choose F hF using recData
      have smaller (x : X) (hx : x ∈ S) : (p.cell x).card < S.card :=
        Finset.card_lt_card (lt_of_le_of_ne (p.sub x hx) (p.proper x hx))
      have data (x : X) (hx : x ∈ S) : Bounds (p.cell x) D (F (p.cell x)) :=
        hF _ ⟨hn ▸ smaller x hx, fun _ h => hS (p.sub x hx h)⟩
      let f : ℕ → X → E := fun i x => match i with
        | 0 => p.chart (p.rep x) - p.chart (p.rep o)
        | j+1 => F (p.cell x) j x
      have cap (x : X) (hx : x ∈ S) (L : ℝ)
          (hL : ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ L) :
          ∀ u ∈ p.cell x, ∀ v ∈ p.cell x, dist u v ≤ L/4 := by
        obtain ⟨y, hy, hout⟩ : ∃ y ∈ S, y ∉ p.cell x := by
          by_contra! he
          exact p.proper x hx (le_antisymm (p.sub x hx) (fun y hy => he y hy))
        have hne : p.cell x ≠ p.cell y := fun e => hout (e ▸ p.own y hy)
        intro u hu v hv
        linarith [p.spread x hx y hy hne u hu v hv,
          hL _ (p.sub x hx (p.mark x hx)) _ (p.sub y hy (p.mark y hy))]
      refine ⟨f, ⟨?_, ?_⟩⟩
      · intro x hx L hL j
        cases j with
        | zero =>
          simpa [f, ← dist_eq_norm] using
            ((p.chart_bounds x hx o ho).2.trans (mul_le_mul_of_nonneg_left
              (hL _ (p.sub x hx (p.mark x hx)) _ (p.sub o ho (p.mark o ho))) hD))
        | succ j =>
          calc
            ‖f (j+1) x‖ ≤ D * (L/4) * (1/4 : ℝ)^j :=
              (data x hx).size x (p.own x hx) _ (cap x hx L hL) j
            _ = _ := by rw [pow_succ]; ring
      · intro x hx y hy hxy
        by_cases he : p.cell x = p.cell y
        · have hyc : y ∈ p.cell x := he ▸ p.own y hy
          obtain ⟨t, ht, R, lo, up, eqs, a, b, tail⟩ :=
            (data x hx).first_split x (p.own x hx) y hyc hxy
          refine ⟨t+1, by have := smaller x hx; omega, R, lo, up, ?_, ?_, ?_, ?_⟩
          · intro i hi
            cases i with
            | zero => simp [f, p.same x hx y hy he]
            | succ i =>
              change F (p.cell x) i x = F (p.cell y) i y
              rw [← he]
              exact eqs i (by omega)
          · simpa only [f, ← he] using a
          · simpa only [f, ← he] using b
          · intro j
            have hi : t+1+1+j = (t+1+j)+1 := by omega
            rw [hi]
            simpa only [f, ← he] using tail j
        · let R := dist (p.rep x) (p.rep y)
          have dx : ∀ u ∈ p.cell x, ∀ v ∈ p.cell x, dist u v ≤ R/4 := by
            intro u hu v hv
            dsimp [R]
            linarith [p.spread x hx y hy he u hu v hv]
          have dy : ∀ u ∈ p.cell y, ∀ v ∈ p.cell y, dist u v ≤ R/4 := by
            intro u hu v hv
            have h := p.spread y hy x hx (Ne.symm he) u hu v hv
            rw [dist_comm (p.rep y) (p.rep x)] at h
            dsimp [R]
            linarith
          have legs : dist x (p.rep x) + dist y (p.rep y) ≤ R/2 := by
            linarith [dx x (p.own x hx) _ (p.mark x hx), dy y (p.own y hy) _ (p.mark y hy)]
          obtain ⟨lo, up⟩ := fork_perturb_half x y (p.rep x) (p.rep y) legs
          refine ⟨0, by omega, R, lo, up, by simp, ?_, ?_, ?_⟩
          · simpa [f, R] using (p.chart_bounds x hx y hy).1
          · simpa [f, R] using (p.chart_bounds x hx y hy).2
          · intro j
            have hi : 0+1+j = j+1 := by omega
            rw [hi]
            have a := (data x hx).size x (p.own x hx) _ dx j
            have b := (data y hy).size y (p.own y hy) _ dy j
            calc
              dist (f (j+1) x) (f (j+1) y)
                  ≤ ‖F (p.cell x) j x‖ + ‖F (p.cell y) j y‖ := by
                      simpa [f] using dist_triangle (F (p.cell x) j x) 0 (F (p.cell y) j y)
              _ ≤ D*(R/4)*(1/4 : ℝ)^j + D*(R/4)*(1/4 : ℝ)^j := add_le_add a b
              _ = _ := by rw [pow_succ]; ring
    · refine ⟨fun _ _ => 0, ⟨?_, ?_⟩⟩
      · intro x hx L hL j
        have hL' : 0 ≤ L := by simpa using hL x hx x hx
        simpa only [norm_zero] using
          mul_nonneg (mul_nonneg hD hL') (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) j)
      · intro x hx y hy hxy
        exact (hxy (Finset.card_le_one.mp (by omega : S.card ≤ 1) x hx y hy)).elim

end ClusterLayers
```
