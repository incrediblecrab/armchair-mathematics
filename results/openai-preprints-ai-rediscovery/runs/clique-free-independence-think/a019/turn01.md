```lean
open scoped BigOperators

/-- A finite certificate for extracting an induced candidate counterexample.
It suffices to cover the forbidden configurations by cores: several cliques or
independent sets can be charged to the same core. The last inequality controls
the surviving order and edge count simultaneously. -/
open Classical in
theorem induced_ramsey_core_certificate
    {V : Type} [Fintype V] (G : SimpleGraph V) (r k : ℕ)
    (B : Finset (Finset V)) (hne : ∀ A ∈ B, A.Nonempty)
    (hcover : ∀ C : Finset V,
      (C.card = r ∧ G.IsClique (C : Set V)) ∨
      (C.card = k ∧ G.IsIndepSet (C : Set V)) →
        ∃ A ∈ B, A ⊆ C)
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hp' : ∀ v, p v ≤ 1)
    (w : ℝ) (hw : 0 ≤ w) :
    let E := Finset.univ.filter (fun C : Finset V =>
      C.card = 2 ∧ G.IsClique (C : Set V))
    ∃ U : Finset V,
      (∀ C ⊆ U, ¬ ((C.card = r ∧ G.IsClique (C : Set V)) ∨
        (C.card = k ∧ G.IsIndepSet (C : Set V)))) ∧
      (∑ v, p v) - (∑ A ∈ B, ∏ v ∈ A, p v) -
          w * (∑ e ∈ E, ∏ v ∈ e, p v) ≤
        (U.card : ℝ) - w * ((E.filter (fun e => e ⊆ U)).card : ℝ) := by
  classical
  let E := Finset.univ.filter (fun C : Finset V =>
    C.card = 2 ∧ G.IsClique (C : Set V))
  let mass (T S C : Finset V) : ℝ :=
    if C ⊆ S then ∏ x ∈ T ∩ C, p x else 0
  let score (T S : Finset V) : ℝ :=
    (∑ v : V, mass T S {v}) - (∑ A ∈ B, mass T S A) -
      w * (∑ e ∈ E, mass T S e)
  have splitMass (T S : Finset V) (v : V) (hv : v ∉ T) (C : Finset V) :
      mass (insert v T) S C =
        p v * mass T S C + (1 - p v) * mass T (S.erase v) C := by
    by_cases hc : C ⊆ S
    · by_cases ha : v ∈ C
      · have he : ¬ C ⊆ S.erase v := fun h => (Finset.mem_erase.mp (h ha)).1 rfl
        have hi : insert v T ∩ C = insert v (T ∩ C) := by
          ext x
          by_cases h : x = v <;> simp [h, ha]
        have hv' : v ∉ T ∩ C := fun h => hv (Finset.mem_inter.mp h).1
        simp [mass, hc, he, hi, hv']
      · have he : C ⊆ S.erase v := fun x hx =>
          Finset.mem_erase.mpr ⟨fun e => ha (e ▸ hx), hc hx⟩
        have hi : insert v T ∩ C = T ∩ C := by
          ext x
          by_cases h : x = v <;> simp [h, ha]
        simp only [mass, if_pos hc, if_pos he, hi]
        ring
    · have he : ¬ C ⊆ S.erase v := fun h =>
        hc (fun x hx => (Finset.mem_erase.mp (h hx)).2)
      simp [mass, hc, he]
  have splitScore (T S : Finset V) (v : V) (hv : v ∉ T) :
      score (insert v T) S =
        p v * score T S + (1 - p v) * score T (S.erase v) := by
    have hs {ι : Type} (L : Finset ι) (f : ι → Finset V) :
        (∑ i ∈ L, mass (insert v T) S (f i)) =
          p v * (∑ i ∈ L, mass T S (f i)) +
          (1 - p v) * (∑ i ∈ L, mass T (S.erase v) (f i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => splitMass T S v hv (f i)
    simp only [score]
    rw [hs Finset.univ (fun v : V => {v}), hs B id, hs E id]
    ring
  have round (T S : Finset V) : ∃ U : Finset V, score T S ≤ score ∅ U := by
    induction T using Finset.induction_on generalizing S with
    | empty => exact ⟨S, le_rfl⟩
    | @insert v T hv ih =>
      rw [splitScore T S v hv]
      by_cases h : score T S ≤ score T (S.erase v)
      · obtain ⟨U, hu⟩ := ih (S.erase v)
        refine ⟨U, le_trans ?_ hu⟩
        nlinarith only [mul_nonneg (hp v) (sub_nonneg.mpr h)]
      · obtain ⟨U, hu⟩ := ih S
        refine ⟨U, le_trans ?_ hu⟩
        nlinarith only [mul_nonneg (sub_nonneg.mpr (hp' v))
          (sub_nonneg.mpr (le_of_not_ge h))]
  obtain ⟨S, hS⟩ := round Finset.univ Finset.univ
  have count {ι : Type} (L : Finset ι) (q : ι → Prop) :
      (∑ i ∈ L, if q i then (1 : ℝ) else 0) = ((L.filter q).card : ℝ) := by
    rw [← Finset.sum_filter] <;> simp
  have htop : score Finset.univ Finset.univ =
      (∑ v, p v) - (∑ A ∈ B, ∏ v ∈ A, p v) -
        w * (∑ e ∈ E, ∏ v ∈ e, p v) := by
    simp [score, mass]
  have hbottom : score ∅ S =
      (S.card : ℝ) - ((B.filter (fun A => A ⊆ S)).card : ℝ) -
        w * ((E.filter (fun e => e ⊆ S)).card : ℝ) := by
    have hf : Finset.univ.filter (fun v : V => v ∈ S) = S := by ext; simp
    simp only [score, mass, Finset.empty_inter, Finset.prod_empty,
      Finset.singleton_subset_iff, count, hf]
  rw [htop, hbottom] at hS
  let A := B.filter (fun C => C ⊆ S)
  let rep (a : A) : V := (hne a.val (Finset.mem_filter.mp a.property).1).choose
  have hrep (a : A) : rep a ∈ a.val :=
    (hne a.val (Finset.mem_filter.mp a.property).1).choose_spec
  let H := Finset.univ.image rep
  have hH : H.card ≤ A.card := by
    calc
      H.card ≤ (Finset.univ : Finset ↥A).card := Finset.card_image_le
      _ = A.card := by simp
  have hHS : H ⊆ S := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    exact ((Finset.mem_filter.mp a.property).2 : a.val ⊆ S) (hrep a)
  refine ⟨S \ H, ?_, ?_⟩
  · intro C hC hbad
    obtain ⟨K, hKB, hKC⟩ := hcover C hbad
    have hK : K ⊆ S \ H := fun x hx => hC (hKC hx)
    have hKA : K ∈ A := Finset.mem_filter.mpr
      ⟨hKB, fun x hx => (Finset.mem_sdiff.mp (hK hx)).1⟩
    let a : A := ⟨K, hKA⟩
    have ha : rep a ∈ H := Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    exact (Finset.mem_sdiff.mp (hK (hrep a))).2 ha
  · have hs : (S.card : ℝ) - (A.card : ℝ) ≤ ((S \ H).card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hHS, Nat.cast_sub (Finset.card_le_card hHS)]
      exact sub_le_sub_left (by exact_mod_cast hH) _
    have hm : E.filter (fun e => e ⊆ S \ H) ⊆ E.filter (fun e => e ⊆ S) := by
      intro e he
      obtain ⟨heE, heS⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨heE, fun x hx => (Finset.mem_sdiff.mp (heS hx)).1⟩
    have he : ((E.filter (fun e => e ⊆ S \ H)).card : ℝ) ≤
        ((E.filter (fun e => e ⊆ S)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hm
    exact hS.trans (sub_le_sub hs (mul_le_mul_of_nonneg_left he hw))
```
