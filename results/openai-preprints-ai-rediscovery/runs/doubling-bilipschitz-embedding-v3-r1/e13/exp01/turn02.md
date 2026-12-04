```lean
namespace BoxWhitney

def ScalarLip {X : Type*} [PseudoMetricSpace X] (g : X → ℝ) : Prop :=
  ∀ x y, |g x - g y| ≤ dist x y

-- Besides extension, the envelope with v = 0 provides distance-to-color detectors.
theorem scalar_envelope {X T : Type*} [PseudoMetricSpace X]
    (p : T → X) (v : T → ℝ)
    (hv : ∀ i j, |v i - v j| ≤ dist (p i) (p j)) :
    ∃ g : X → ℝ, ScalarLip g ∧ (∀ t, g (p t) = v t) ∧
      ∀ x L, Nonempty T → (∀ t, L ≤ v t + dist x (p t)) → L ≤ g x := by
  classical
  by_cases hn : Nonempty T
  · obtain ⟨o⟩ := hn
    let V (x : X) : Set ℝ := Set.range (fun t => v t + dist x (p t))
    have ne (x : X) : (V x).Nonempty := ⟨_, o, rfl⟩
    have bd (x : X) : BddBelow (V x) := by
      refine ⟨v o - dist (p o) x, ?_⟩
      intro z hz
      obtain ⟨t, rfl⟩ := hz
      linarith [le_abs_self (v o - v t), hv o t, dist_triangle (p o) x (p t)]
    let g (x : X) := sInf (V x)
    have upper (x : X) (t : T) : g x ≤ v t + dist x (p t) :=
      csInf_le (bd x) ⟨t, rfl⟩
    have lower (x : X) (L : ℝ) (hL : ∀ t, L ≤ v t + dist x (p t)) : L ≤ g x := by
      apply le_csInf (ne x)
      rintro _ ⟨t, rfl⟩
      exact hL t
    have one (x y : X) : g x - g y ≤ dist x y := by
      have h := lower y (g x - dist x y) (fun t => by
        linarith [upper x t, dist_triangle x y (p t)])
      linarith
    refine ⟨g, ?_, ?_, fun x L _ => lower x L⟩
    · intro x y
      apply abs_le.mpr
      exact ⟨by linarith [one y x, dist_comm y x], one x y⟩
    · intro t
      apply le_antisymm
      · simpa using upper (p t) t
      · apply lower
        intro s
        linarith [hv t s, le_abs_self (v t - v s)]
  · refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · intro x y
      simpa using (dist_nonneg : 0 ≤ dist x y)
    · intro t
      exact (hn ⟨t⟩).elim
    · intro _ _ h
      exact (hn h).elim

-- Center conflicts only need to be tested at the *smaller* radius.
theorem core_separation {a b d Q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hQ : 128 ≤ Q) (hfar : Q * min a b ≤ d) (hslow : 128 * |a-b| ≤ d) :
    2 * (16*a + 16*b) ≤ d := by
  have H := (mul_le_mul_of_nonneg_right hQ (le_min ha hb)).trans hfar
  rcases le_total a b with h | h
  · rw [min_eq_left h] at H
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at hslow
    linarith
  · rw [min_eq_right h] at H
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hslow
    linarith

-- One copy of the local target per color suffices, even for infinitely many balls.
-- On every core the global coordinates agree with the local ones up to translation.
theorem paste_colored_cores {X C J I : Type*} [PseudoMetricSpace X]
    (p : C → X) (R : C → ℝ) (col : C → J) (hR : ∀ c, 0 ≤ R c)
    (hsep : ∀ c e, c ≠ e → col c = col e →
      2 * (R c + R e) ≤ dist (p c) (p e))
    (F : C → I → X → ℝ)
    (hF : ∀ c i x y, dist x (p c) ≤ R c → dist y (p c) ≤ R c →
      |F c i x - F c i y| ≤ dist x y) :
    ∃ G : J → I → X → ℝ, (∀ j i, ScalarLip (G j i)) ∧
      ∀ c i x, dist x (p c) ≤ R c →
        G (col c) i x = F c i x - F c i (p c) := by
  classical
  let V (c : C) (i : I) (x : X) := F c i x - F c i (p c)
  have size (c : C) (i : I) (x : X) (hx : dist x (p c) ≤ R c) :
      |V c i x| ≤ R c :=
    (hF c i x (p c) hx (by simpa using hR c)).trans hx
  have ctrl (c e : C) (hj : col c = col e) (i : I) (x y : X)
      (hx : dist x (p c) ≤ R c) (hy : dist y (p e) ≤ R e) :
      |V c i x - V e i y| ≤ dist x y := by
    by_cases he : c = e
    · subst e
      simpa only [V, sub_sub_sub_cancel_right] using hF c i x y hx hy
    · have ht := dist_triangle (p c) x (p e)
      rw [dist_comm (p c) x] at ht
      calc
        |V c i x - V e i y| ≤ |V c i x| + |V e i y| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (V c i x) (-V e i y)
        _ ≤ R c + R e := add_le_add (size c i x hx) (size e i y hy)
        _ ≤ dist x y := by
          linarith [hsep c e he hj, dist_triangle x y (p e)]
  have build (j : J) (i : I) : ∃ g : X → ℝ, ScalarLip g ∧
      ∀ c, col c = j → ∀ x, dist x (p c) ≤ R c → g x = V c i x := by
    let T := {t : C × X // col t.1 = j ∧ dist t.2 (p t.1) ≤ R t.1}
    let pos (t : T) := t.val.2
    let val (t : T) := V t.val.1 i t.val.2
    have H (s t : T) : |val s - val t| ≤ dist (pos s) (pos t) :=
      ctrl _ _ (s.property.1.trans t.property.1.symm) i _ _ s.property.2 t.property.2
    obtain ⟨g, hg, eqg, _⟩ := scalar_envelope pos val H
    exact ⟨g, hg, fun c hc x hx => eqg ⟨(c,x), hc, hx⟩⟩
  choose G hG hEq using build
  exact ⟨G, hG, fun c i x hx => hEq (col c) i c rfl x hx⟩

end BoxWhitney
```
