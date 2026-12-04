```lean
namespace BoxAssembly

universe u

abbrev Ax {n : ℕ} (w v : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i ≠ 0 ∧ v i ≠ w i)

def Chart (X I : Type*) [PseudoMetricSpace X] (K : ℝ) : Prop :=
  ∃ g : I → X → ℝ, (∀ i x y, |g i x-g i y| ≤ dist x y) ∧
    ∀ x y, ∃ i, dist x y ≤ K*|g i x-g i y|

def Pack (X : Type*) [PseudoMetricSpace X] (b : ℕ) : Prop :=
  ∀ (m : ℕ) (x : X) (t : ℝ), 0 < t → ∀ A : Finset X,
    (∀ y ∈ A, dist y x < (2:ℝ)^m*t) →
    (∀ y ∈ A, ∀ z ∈ A, y ≠ z → 2*t ≤ dist y z) → A.card ≤ b^m

def PinClosed {X : Type*} {n : ℕ} (u : X → Fin n → ℝ) (w : Fin n → ℝ) : Prop :=
  ∀ x i, i ∈ Ax w (u x) → ∀ t : ℝ, t = 0 ∨ t = w i →
    ∃ z, u z = Function.update (u x) i t

def Chord {X : Type*} [PseudoMetricSpace X] {n : ℕ} (u : X → Fin n → ℝ) : Prop :=
  ∀ x y, dist x y ^ 2 = ∑ k, (u x k-u y k)^2

def Nets (X J : Type*) [PseudoMetricSpace X] (Q : ℝ) : Prop :=
  ∀ r : X → ℝ, (∀ x, 0 ≤ r x) → (∀ x y, 128*|r x-r y| ≤ dist x y) →
    ∃ C : Finset X, (∀ c ∈ C, 0 < r c) ∧
      (∀ x, 0 < r x → ∃ c ∈ C, dist x c ≤ 2*r x) ∧
      ∃ col : X → J, ∀ c ∈ C, ∀ e ∈ C, c ≠ e → col c = col e →
        Q*min (r c) (r e) ≤ dist c e

def BallChart {X : Type*} [PseudoMetricSpace X] (L : Type*) (c : X) (h K : ℝ) : Prop :=
  ∃ F : L → X → ℝ,
    (∀ l x y, dist x c < h → dist y c < h → |F l x-F l y| ≤ dist x y) ∧
    ∀ x y, dist x c < h → dist y c < h → ∃ l, dist x y ≤ K*|F l x-F l y|

abbrev StepIx (I J : Type*) := Unit ⊕ (I ⊕ (J ⊕ (J × Option I)))

theorem pack_sub {X : Type*} [PseudoMetricSpace X] {b : ℕ} (p : Pack X b) (Z : Set X) :
    Pack Z b := by
  classical
  intro m x t ht A hball hsep
  let e : Z ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
  have H := p m x.val t ht (A.map e)
  rw [← Finset.card_map (f := e)]
  apply H
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    exact hball z hz
  · intro y hy z hz hne
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
    exact hsep v hv w hw (fun h => hne (congrArg e h))

theorem pin_drop {n j : ℕ} {w v : Fin n → ℝ} {i : Fin n} {t : ℝ}
    (hi : i ∈ Ax w v) (ht : t = 0 ∨ t = w i) (hd : (Ax w v).card ≤ j+1) :
    (Ax w (Function.update v i t)).card ≤ j := by
  classical
  have sub : Ax w (Function.update v i t) ⊆ (Ax w v).erase i := by
    intro k hk
    have H := (Finset.mem_filter.mp hk).2
    by_cases he : k = i
    · subst k
      simp only [Function.update_self] at H
      exact (ht.elim H.1 H.2).elim
    · exact Finset.mem_erase.mpr ⟨he, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa only [Function.update_of_ne he] using H⟩⟩
  have H := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hi] at H
  omega

theorem reindex {X I : Type*} [PseudoMetricSpace X] [Fintype I] {K : ℝ}
    (h : Chart X I K) : Chart X (Fin (Fintype.card I)) K := by
  classical
  obtain ⟨g,hl,hd⟩ := h
  let e := Fintype.equivFin I
  refine ⟨fun i => g (e.symm i), fun i => hl _, ?_⟩
  intro x y
  obtain ⟨i,hi⟩ := hd x y
  exact ⟨e i, by simpa only [e.symm_apply_apply] using hi⟩

-- The four arguments are interfaces for previously developed pieces, so the
-- induction can be checked independently of their implementation.
theorem finite_rank_induction (b : ℕ)
    (vertex : ∀ {X : Type u} [PseudoMetricSpace X] [Fintype X], Pack X b →
      (∀ x y z : X, dist x z^2 ≤ dist x y^2+dist y z^2) →
      Chart X (Fin 6 × Fin (b^12+1)) 36)
    (net : ∀ {X : Type u} [PseudoMetricSpace X] [Fintype X], Pack X b →
      ∀ Q : ℝ, 1 ≤ Q → ∀ m : ℕ, 2*Q*(Q+1) ≤ (2:ℝ)^m → Nets X (Fin (b^m+1)) Q)
    (localChart : ∀ {X : Type u} [PseudoMetricSpace X] {n j k : ℕ}
      (v : X → Fin n → ℝ) (w : Fin n → ℝ), Chord v → PinClosed v w →
      (∀ x, (Ax w (v x)).card ≤ j+1) → ∀ K : ℝ, 1 ≤ K →
      Chart {x : X // (Ax w (v x)).card ≤ j} (Fin k) K →
      ∀ c h, 0 < h → (∀ z : {x : X // (Ax w (v x)).card ≤ j}, h ≤ dist c (z : X)) →
      BallChart (Option (Fin k)) c h (K+1))
    (glue : ∀ {X : Type u} [PseudoMetricSpace X] {k M : ℕ} (Z : Set X)
      (a : X → Z), (∀ x (z : Z), dist x (a x : X) ≤ dist x (z : X)) →
      ∀ K U : ℝ, 1 ≤ K → U = 1024*(K+1) → Chart Z (Fin k) K →
      Nets X (Fin M) (2*(U+8)) →
      (∀ c h, 0 < h → (∀ z : Z, h ≤ dist c (z : X)) →
        BallChart (Option (Fin k)) c h (K+1)) → Chart X (StepIx (Fin k) (Fin M)) U)
    (s : ℕ) :
    ∃ k : ℕ, ∃ K : ℝ, 1 ≤ K ∧
      ∀ {X : Type u} [PseudoMetricSpace X] [Fintype X] {n : ℕ}
        (v : X → Fin n → ℝ) (w : Fin n → ℝ), Chord v → PinClosed v w →
        Pack X b → (∀ x, (Ax w (v x)).card ≤ s) → Chart X (Fin k) K := by
  classical
  induction s with
  | zero =>
    refine ⟨Fintype.card (Fin 6 × Fin (b^12+1)),36,by norm_num,?_⟩
    intro X _ _ n v w chord _ pack rank
    apply reindex
    apply vertex pack
    have endpt (x : X) (i : Fin n) : v x i = 0 ∨ v x i = w i := by
      by_contra! h
      have hi : i ∈ Ax w (v x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      have H := Finset.card_pos.mpr ⟨i,hi⟩
      have E := rank x
      omega
    intro x y z
    simp only [chord x z, chord x y, chord y z, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rcases endpt x i with hx | hx <;> rcases endpt y i with hy | hy <;>
      rcases endpt z i with hz | hz <;> rw [hx,hy,hz] <;> nlinarith only [sq_nonneg (w i)]
  | succ j ih =>
    obtain ⟨k,K,hK,prev⟩ := ih
    let U := 1024*(K+1)
    let Q := 2*(U+8)
    have hQ : 1 ≤ Q := by dsimp [Q,U]; linarith
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2*Q*(Q+1)) (by norm_num : (1:ℝ) < 2)
    let M := b^m+1
    refine ⟨Fintype.card (StepIx (Fin k) (Fin M)),U,by dsimp [U]; linarith,?_⟩
    intro X _ _ n v w chord pins pack rank
    apply reindex
    let Z : Set X := {x | (Ax w (v x)).card ≤ j}
    let vZ (z : Z) := v z.val
    have pinZ : PinClosed vZ w := by
      intro x i hi t ht
      obtain ⟨z,hz⟩ := pins x.val i hi t ht
      have hdim := x.property
      change (Ax w (v x.val)).card ≤ j at hdim
      have mem : z ∈ Z := by
        change (Ax w (v z)).card ≤ j
        rw [hz]
        exact pin_drop hi ht (Nat.le_succ_of_le hdim)
      exact ⟨⟨z,mem⟩,hz⟩
    have lowerChart : Chart Z (Fin k) K :=
      prev vZ w (fun x y => chord x.val y.val) pinZ (pack_sub pack Z) (fun x => x.property)
    have hasLower (x : X) : Nonempty Z := by
      by_cases hx : x ∈ Z
      · exact ⟨⟨x,hx⟩⟩
      · change ¬ (Ax w (v x)).card ≤ j at hx
        obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (Ax w (v x)).card by omega)
        obtain ⟨z,hz⟩ := pins x i hi 0 (Or.inl rfl)
        refine ⟨⟨z,?_⟩⟩
        change (Ax w (v z)).card ≤ j
        rw [hz]
        exact pin_drop hi (Or.inl rfl) (rank x)
    have near (x : X) : ∃ a : Z, ∀ z : Z, dist x (a : X) ≤ dist x (z : X) := by
      obtain ⟨z⟩ := hasLower x
      obtain ⟨p,_,hp⟩ := Finset.exists_min_image (Finset.univ : Finset Z)
        (fun a : Z => dist x (a : X)) ⟨z,Finset.mem_univ _⟩
      exact ⟨p, fun y => hp y (Finset.mem_univ _)⟩
    choose a ha using near
    exact glue Z a ha K U hK rfl lowerChart (net pack Q hQ m hm.le)
      (localChart v w chord pins rank K hK lowerChart)

end BoxAssembly
```
