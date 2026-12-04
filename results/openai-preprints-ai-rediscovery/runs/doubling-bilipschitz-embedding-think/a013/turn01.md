```lean
namespace DemandCycles

-- The list is traversed from right to left. A demand pays τ; travel between
-- demands costs the actual metric distance.
def gain {X I : Type*} [PseudoMetricSpace X]
    (p q : I → X) (τ : I → ℝ) (s : X) : List I → X → ℝ
  | [], z => -dist s z
  | i :: l, z => gain p q τ s l (p i) + τ i - dist (q i) z

def NoProfitableCycle {X I : Type*} [PseudoMetricSpace X]
    (p q : I → X) (τ : I → ℝ) : Prop :=
  ∀ (i : I) (l : List I), l.Nodup → i ∉ l →
    gain p q τ (q i) l (p i) + τ i ≤ 0

private theorem potential_iff {X I : Type*} [PseudoMetricSpace X]
    (o : X) (p q : I → X) (τ : I → ℝ) :
    (∃ g : X → ℝ, (∀ x y, g x - g y ≤ dist x y) ∧
      ∀ i, τ i ≤ g (q i) - g (p i)) ↔ NoProfitableCycle p q τ := by
  classical
  constructor
  · rintro ⟨g, hg, hgap⟩
    have bound (s : X) (l : List I) (z : X) :
        gain p q τ s l z ≤ g z - g s := by
      induction l generalizing z with
      | nil =>
        simp only [gain]
        linarith only [hg s z]
      | cons i l ih =>
        simp only [gain]
        linarith only [ih (p i), hgap i, hg (q i) z]
    intro i l _ _
    linarith only [bound (q i) l (p i), hgap i]
  · intro hcyc
    have start (l : List I) (s t z : X) :
        gain p q τ s l z ≤ dist s t + gain p q τ t l z := by
      induction l generalizing z with
      | nil =>
        simp only [gain]
        linarith only [dist_triangle t s z, dist_comm t s]
      | cons i l ih =>
        simp only [gain]
        linarith only [ih (p i)]
    have finish (s : X) (l : List I) (x y : X) :
        gain p q τ s l x ≤ gain p q τ s l y + dist x y := by
      cases l with
      | nil =>
        simp only [gain]
        linarith only [dist_triangle s x y]
      | cons i l =>
        simp only [gain]
        linarith only [dist_triangle (q i) x y]
    have splice (s : X) (i : I) (a b : List I) (x : X) :
        gain p q τ s (a ++ i :: b) x =
          gain p q τ s b (p i) + τ i + gain p q τ (q i) a x := by
      induction a generalizing x with
      | nil => simp [gain, sub_eq_add_neg]
      | cons j a ih =>
        simp only [List.cons_append, gain]
        rw [ih (p j)]
        ring
    have splitPath (i : I) (l : List I) (hl : l.Nodup) (hi : i ∈ l) :
        ∃ a b : List I, l = a ++ i :: b ∧ a.Nodup ∧ i ∉ a ∧ (i :: b).Nodup := by
      induction l with
      | nil => simp at hi
      | cons j l ih =>
        rcases List.mem_cons.mp hi with he | hm
        · subst j
          exact ⟨[], l, rfl, by simp, by simp, hl⟩
        · obtain ⟨hj, hn⟩ := List.nodup_cons.mp hl
          obtain ⟨a, b, he, ha, hia, hb⟩ := ih hn hm
          have hja : j ∉ a := by
            intro h
            apply hj
            rw [he]
            simp [h]
          have hij : i ≠ j := by
            rintro rfl
            exact hj hm
          exact ⟨j :: a, b, by simp [he], List.nodup_cons.mpr ⟨hja, ha⟩,
            by simp [hij, hia], hb⟩
    let vals (z : X) : Set ℝ :=
      {v | ∃ l : List I, l.Nodup ∧ v = gain p q τ o l z}
    have mem (l : List I) (hl : l.Nodup) (z : X) :
        gain p q τ o l z ∈ vals z := ⟨l, hl, rfl⟩
    have ne (z : X) : (vals z).Nonempty := ⟨_, mem [] (by simp) z⟩
    have bd (z : X) : BddAbove (vals z) := by
      refine ⟨dist o z, ?_⟩
      rintro v ⟨l, hl, rfl⟩
      cases l with
      | nil =>
        simp only [gain]
        linarith only [show 0 ≤ dist o z from dist_nonneg]
      | cons i l =>
        obtain ⟨hi, hn⟩ := List.nodup_cons.mp hl
        have hc := hcyc i l hn hi
        simp only [gain]
        linarith only [hc, start l o (q i) (p i), dist_triangle o z (q i),
          dist_comm z (q i)]
    let g (z : X) := sSup (vals z)
    have ub (l : List I) (hl : l.Nodup) (z : X) :
        gain p q τ o l z ≤ g z := le_csSup (bd z) (mem l hl z)
    refine ⟨g, ?_, ?_⟩
    · intro x y
      apply sub_le_iff_le_add.mpr
      apply csSup_le (ne x)
      rintro v ⟨l, hl, rfl⟩
      linarith only [finish o l x y, ub l hl y]
    · intro i
      have hb : g (p i) ≤ g (q i) - τ i := by
        apply csSup_le (ne (p i))
        rintro v ⟨l, hl, rfl⟩
        by_cases hi : i ∈ l
        · obtain ⟨a, b, he, ha, hia, htail⟩ := splitPath i l hl hi
          rw [he, splice o i a b (p i)]
          have hu := ub (i :: b) htail (q i)
          simp only [gain, dist_self, sub_zero] at hu
          linarith only [hu, hcyc i a ha hia]
        · have hu := ub (i :: l) (List.nodup_cons.mpr ⟨hi, hl⟩) (q i)
          simp only [gain, dist_self, sub_zero] at hu
          linarith only [hu]
      linarith only [hb]

def orientedEnd {I X : Type*} (p q : I → X) (rev : I → Bool) (i : I) : X :=
  if rev i = true then q i else p i

-- For finite demands, the right side is a finite combinatorial test:
-- every failed signed coloring has a monochromatic, repetition-free cycle
-- whose total required gap exceeds its total connector length.
theorem scalar_detectors_iff_cycle_coloring {X I : Type*} [PseudoMetricSpace X]
    (o : X) (p q : I → X) (τ : I → ℝ) (k : ℕ) :
    (∃ G : Fin k → X → ℝ, (∀ t x y, G t x - G t y ≤ dist x y) ∧
      ∀ i, ∃ t, τ i ≤ |G t (q i) - G t (p i)|) ↔
    ∃ (color : I → Fin k) (rev : I → Bool), ∀ t : Fin k,
      NoProfitableCycle
        (fun j : {i : I // color i = t} => orientedEnd p q rev j.val)
        (fun j : {i : I // color i = t} => orientedEnd q p rev j.val)
        (fun j : {i : I // color i = t} => τ j.val) := by
  classical
  constructor
  · rintro ⟨G, hG, hit⟩
    choose color hc using hit
    let rev (i : I) := decide (G (color i) (q i) < G (color i) (p i))
    have hor (i : I) : τ i ≤
        G (color i) (orientedEnd q p rev i) - G (color i) (orientedEnd p q rev i) := by
      have h := hc i
      by_cases e : G (color i) (q i) < G (color i) (p i)
      · rw [abs_of_neg (sub_neg.mpr e), neg_sub] at h
        simpa [orientedEnd, rev, e] using h
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt e))] at h
        simpa [orientedEnd, rev, e] using h
    refine ⟨color, rev, ?_⟩
    intro t
    apply (potential_iff o _ _ _).mp
    refine ⟨G t, hG t, ?_⟩
    intro j
    simpa only [j.property] using hor j.val
  · rintro ⟨color, rev, hc⟩
    have pot (t : Fin k) := (potential_iff o _ _ _).mpr (hc t)
    choose G hG hgap using pot
    refine ⟨G, hG, fun i => ⟨color i, ?_⟩⟩
    have h := hgap (color i) ⟨i, rfl⟩
    change τ i ≤ G (color i) (orientedEnd q p rev i) -
      G (color i) (orientedEnd p q rev i) at h
    cases e : rev i with
    | false =>
      refine le_trans ?_ (le_abs_self _)
      simpa [orientedEnd, e] using h
    | true =>
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      simpa [orientedEnd, e] using h

end DemandCycles
```
