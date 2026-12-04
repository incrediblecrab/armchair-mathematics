```lean
namespace DemandCuts

theorem doubling_sibling_colors {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    {Y V : Type*} [Fintype Y] (p : Y → S) (part : ℕ → Y → V)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (near : ∀ i x y, dist (p x) (p y) < r i → part i x = part i y)
    (diam : ∀ i x y, part (i+1) x = part (i+1) y → dist (p x) (p y) ≤ 648*r i) :
    ∃ col : ℕ → Y → Fin (b^11), ∀ i x y, part (i+1) x = part (i+1) y →
      (col i x = col i y ↔ part i x = part i y) := by
  classical
  let B (i : ℕ) (v : V) :=
    (Finset.univ.filter (fun x : Y => part (i+1) x = v)).image (part i)
  have bound (i : ℕ) (v : V) : Fintype.card ↥(B i v) ≤ b^11 := by
    by_cases h : ∃ o, part (i+1) o = v
    · obtain ⟨o, ho⟩ := h
      have reps (z : ↥(B i v)) : ∃ x : Y, part (i+1) x = v ∧ part i x = z.val := by
        obtain ⟨x, hx, he⟩ := Finset.mem_image.mp z.property
        exact ⟨x, (Finset.mem_filter.mp hx).2, he⟩
      choose rep hparent hchild using reps
      have H := prism_pack_labels hb (fun z => p (rep z)) (r i / 2)
        (by linarith [hr i]) 11 (p o) Finset.univ (by
          intro z _
          have D := diam i (rep z) o ((hparent z).trans ho.symm)
          norm_num
          linarith [hr i]) (by
          intro z _ w _ hne
          by_contra! hlt
          have hd : dist (p (rep z)) (p (rep w)) < r i := by linarith only [hlt]
          apply hne
          exact Subtype.ext ((hchild z).symm.trans ((near i _ _ hd).trans (hchild w))))
      simpa only [Finset.card_univ] using H
    · have he : B i v = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hz
        exact h ⟨x, (Finset.mem_filter.mp hx).2⟩
      simp [he]
  let enc (i : ℕ) (v : V) : ↥(B i v) ↪ Fin (b^11) :=
    ⟨fun z => ⟨(Fintype.equivFin _ z).val,
        (Fintype.equivFin _ z).isLt.trans_le (bound i v)⟩, by
      intro x y he
      have hv := congrArg (fun z : Fin (b^11) => z.val) he
      exact (Fintype.equivFin _).injective (Fin.ext hv)⟩
  let label (i : ℕ) (v : V) (x : Y) (hx : part (i+1) x = v) : Fin (b^11) :=
    enc i v ⟨part i x, Finset.mem_image.mpr
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩⟩
  let col (i : ℕ) (x : Y) := label i (part (i+1) x) x rfl
  have eqLabel (i : ℕ) (x : Y) (v : V) (hx : part (i+1) x = v) :
      col i x = label i v x hx := by subst v; rfl
  refine ⟨col, ?_⟩
  intro i x y hxy
  rw [eqLabel i x _ hxy, eqLabel i y _ rfl]
  exact ⟨fun he => congrArg Subtype.val ((enc i _).injective he),
    fun he => congrArg (enc i _) (Subtype.ext he)⟩

def HasWalk {V : Type*} (R : V → V → Prop) (x y : V) (n : ℕ) : Prop :=
  ∃ v : ℕ → V, v 0 = x ∧ v n = y ∧ ∀ i < n, R (v i) (v (i+1))

private theorem append_walk {X : Type*} {R : X → X → Prop} {x y z : X} {n : ℕ}
    (h : HasWalk R x y n) (hyz : R y z) : HasWalk R x z (n+1) := by
  obtain ⟨f, h0, hn, hs⟩ := h
  let g (j : ℕ) := if j ≤ n then f j else z
  refine ⟨g, by simpa [g] using h0, by simp [g], ?_⟩
  intro j hj
  by_cases hlt : j < n
  · simpa [g, hlt.le, show j+1 ≤ n by omega] using hs j hlt
  · have he : j = n := by omega
    subst j
    simpa [g, hn] using hyz

theorem parts_of_no_chain {X : Type*} [MetricSpace X]
    (noChain : ∀ x y : X, x ≠ y →
      ¬ ∃ n, HasWalk (fun u v : X => dist u v < dist x y / 162) x y n)
    (N : ℕ) (h : ℝ) (hh : 0 < h)
    (small : ∀ x y : X, dist x y ≤ 162*h → x = y)
    (large : ∀ x y : X, dist x y < (4:ℝ)^N*h) :
    ∃ part : ℕ → X → Set (Set X),
      Function.Injective (part 0) ∧ (∀ x y, part N x = part N y) ∧
      (∀ i j, i ≤ j → ∀ x y, part i x = part i y → part j x = part j y) ∧
      (∀ i x y, dist x y < (4:ℝ)^i*h → part i x = part i y) ∧
      ∀ i x y, part (i+1) x = part (i+1) y → dist x y ≤ 648*((4:ℝ)^i*h) := by
  classical
  let W (i : ℕ) := (4:ℝ)^i*h
  let closedAt (i : ℕ) (Q : Set X) := ∀ a ∈ Q, ∀ b, dist a b < W i → b ∈ Q
  let part (i : ℕ) (x : X) : Set (Set X) := {Q | closedAt i Q ∧ x ∈ Q}
  have eqv (i : ℕ) (x y : X) :
      part i x = part i y ↔ ∀ Q, closedAt i Q → (x ∈ Q ↔ y ∈ Q) := by
    constructor
    · intro he Q hQ
      have H := Set.ext_iff.mp he Q
      change (closedAt i Q ∧ x ∈ Q ↔ closedAt i Q ∧ y ∈ Q) at H
      simpa only [hQ, true_and] using H
    · intro H
      ext Q
      change (closedAt i Q ∧ x ∈ Q ↔ closedAt i Q ∧ y ∈ Q)
      exact ⟨fun hq => ⟨hq.1, (H Q hq.1).mp hq.2⟩,
        fun hq => ⟨hq.1, (H Q hq.1).mpr hq.2⟩⟩
  have near (i : ℕ) (x y : X) (hxy : dist x y < W i) : part i x = part i y :=
    (eqv i x y).mpr fun Q hQ =>
      ⟨fun hx => hQ x hx y hxy, fun hy => hQ y hy x (dist_comm x y ▸ hxy)⟩
  have bound (i : ℕ) (x y : X) (he : part i x = part i y) :
      dist x y ≤ 162 * W i := by
    by_contra! hlt
    have hpos : 0 < W i := by dsimp [W]; positivity
    have hxy : x ≠ y := by
      rintro rfl
      rw [dist_self] at hlt
      linarith
    let B : Set X := {z | ∃ n, HasWalk (fun u v : X => dist u v < W i) x z n}
    have hB : closedAt i B := by
      rintro a ⟨n, hn⟩ b hab
      exact ⟨n+1, append_walk hn hab⟩
    have hx : x ∈ B := ⟨0, fun _ => x, rfl, rfl, by simp⟩
    obtain ⟨n, v, h0, hn, hs⟩ := ((eqv i x y).mp he B hB).mp hx
    apply noChain x y hxy
    exact ⟨n, v, h0, hn, fun j hj => (hs j hj).trans (by linarith only [hlt])⟩
  refine ⟨part, fun {x y} he => small x y (by simpa [W] using bound 0 x y he),
    fun x y => near N x y (large x y), ?_, near, ?_⟩
  · intro i j hij x y hpart
    apply (eqv j x y).mpr
    intro Q hQ
    apply (eqv i x y).mp hpart Q
    intro a ha b hab
    exact hQ a ha b (hab.trans_le (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (4:ℝ)) hij) hh.le))
  · intro i x y he
    have H := bound (i+1) x y he
    dsimp [W] at H
    rw [pow_succ] at H
    linarith only [H]

end DemandCuts
```
