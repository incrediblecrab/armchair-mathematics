```lean
namespace BoxLink

noncomputable section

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

abbrev StepIx (I J L : Type*) := Unit ⊕ (I ⊕ (J ⊕ (J × L)))

-- These are the signatures of the four component proofs, specialized to Type 0.
def NetPart : Prop :=
  ∀ {X : Type} [PseudoMetricSpace X] {b : ℕ}, Pack X b →
    ∀ r : X → ℝ, (∀ x, 0 ≤ r x) → (∀ x y, 128*|r x-r y| ≤ dist x y) →
    ∀ Q : ℝ, 1 ≤ Q → ∀ m : ℕ, 2*Q*(Q+1) ≤ (2:ℝ)^m → ∀ A : Finset X,
    ∃ C : Finset X, C ⊆ A ∧ (∀ c ∈ C, 0 < r c) ∧
      (∀ x ∈ A, 0 < r x → ∃ c ∈ C, dist x c ≤ 2*r x) ∧
      ∃ col : X → Fin (b^m+1), ∀ c ∈ C, ∀ e ∈ C, c ≠ e → col c = col e →
        Q*min (r c) (r e) ≤ dist c e

def VertexPart : Prop :=
  ∀ {X J : Type} [PseudoMetricSpace X] [Fintype X] [Nonempty J],
    (∀ x y z : X, dist x z^2 ≤ dist x y^2+dist y z^2) →
    (∀ R : ℝ, 0 < R → ∃ C : Finset X, ∃ col : X → J,
      (∀ x, ∃ c ∈ C, dist x c ≤ R/2) ∧
      ∀ c ∈ C, ∀ e ∈ C, c ≠ e → col c = col e → 8*R ≤ dist c e) →
    Chart X (Fin 6 × J) 36

def PinPart : Prop :=
  ∀ {X I : Type} [PseudoMetricSpace X] {n : ℕ}
    (v : X → Fin n → ℝ) (w : Fin n → ℝ) (j : ℕ), Chord v →
    (∀ x, (Ax w (v x)).card ≤ j+1) → PinClosed v w →
    ∀ (B : I → X → ℝ) (K : ℝ), 0 ≤ K →
    (∀ l x y, (Ax w (v x)).card ≤ j → (Ax w (v y)).card ≤ j →
      |B l x-B l y| ≤ dist x y) →
    (∀ x y, (Ax w (v x)).card ≤ j → (Ax w (v y)).card ≤ j →
      ∃ l, dist x y ≤ K*|B l x-B l y|) →
    ∀ (c : X) (h : ℝ), 0 < h → (∀ z, (Ax w (v z)).card ≤ j → h ≤ dist c z) →
    BallChart (Option I) c h (K+1)

def GluePart : Prop :=
  ∀ {X I J L : Type} [PseudoMetricSpace X] (Z : Set X) (a : X → Z),
    (∀ x (z : Z), dist x (a x : X) ≤ dist x (z : X)) →
    ∀ K U : ℝ, 1 ≤ K → U = 1024*(K+1) →
    ∀ B : I → Z → ℝ, (∀ i x y, |B i x-B i y| ≤ dist x y) →
    (∀ x y, ∃ i, dist x y ≤ K*|B i x-B i y|) →
    Nets X J (2*(U+8)) →
    (∀ c h, 0 < h → (∀ z : Z, h ≤ dist c (z : X)) → BallChart L c h (K+1)) →
    Chart X (StepIx I J L) U

theorem useNet (net : NetPart) {X : Type} [PseudoMetricSpace X] [Fintype X]
    {b : ℕ} (p : Pack X b) (Q : ℝ) (hQ : 1 ≤ Q) (m : ℕ)
    (hm : 2*Q*(Q+1) ≤ (2:ℝ)^m) : Nets X (Fin (b^m+1)) Q := by
  intro r hr slow
  obtain ⟨C,_,pos,h,col,sep⟩ := net p r hr slow Q hQ m hm Finset.univ
  exact ⟨C,pos,fun x => h x (Finset.mem_univ _),col,sep⟩

theorem useVertex (net : NetPart) (vertex : VertexPart)
    {X : Type} [PseudoMetricSpace X] [Fintype X] {b : ℕ} (p : Pack X b)
    (tri : ∀ x y z : X, dist x z^2 ≤ dist x y^2+dist y z^2) :
    Chart X (Fin 6 × Fin (b^12+1)) 36 := by
  apply vertex tri
  intro R hR
  obtain ⟨C,_,hc,col,sep⟩ :=
    useNet net p 32 (by norm_num) 12 (by norm_num) (fun _ => R/4)
      (fun _ => by positivity) (fun x y => by simp)
  refine ⟨C,col,?_,?_⟩
  · intro x
    obtain ⟨c,hm,hd⟩ := hc x (by positivity)
    exact ⟨c,hm,by linarith only [hd]⟩
  · intro c hm e he hne hcol
    have H := sep c hm e he hne hcol
    simp only [min_self] at H
    linarith only [H]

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

def FiniteResult (b s k : ℕ) (K : ℝ) : Prop :=
  ∀ {X : Type} [PseudoMetricSpace X] [Fintype X] {n : ℕ}
    (v : X → Fin n → ℝ) (w : Fin n → ℝ), Chord v → PinClosed v w →
    Pack X b → (∀ x, (Ax w (v x)).card ≤ s) → Chart X (Fin k) K

theorem finite_rank_induction (net : NetPart) (vertex : VertexPart)
    (pin : PinPart) (glue : GluePart) (b s : ℕ) :
    ∃ k : ℕ, ∃ K : ℝ, 1 ≤ K ∧ FiniteResult b s k K := by
  classical
  induction s with
  | zero =>
    refine ⟨Fintype.card (Fin 6 × Fin (b^12+1)),36,by norm_num,?_⟩
    intro X _ _ n v w chord _ pack rank
    apply reindex
    apply useVertex net vertex pack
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
    refine ⟨Fintype.card (StepIx (Fin k) (Fin M) (Option (Fin k))),
      U,by dsimp [U]; linarith,?_⟩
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
    obtain ⟨g,hl,hd⟩ :=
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
    refine glue Z a ha K U hK rfl g hl hd (useNet net pack Q hQ m hm.le) ?_
    let B (i : Fin k) (x : X) : ℝ := if hx : x ∈ Z then g i ⟨x,hx⟩ else 0
    have eqB (x : X) (hx : x ∈ Z) (i : Fin k) : B i x = g i ⟨x,hx⟩ := by simp [B,hx]
    intro c h hh lower
    refine pin v w j chord rank pins B K (by linarith) ?_ ?_ c h hh ?_
    · intro l x y hx hy
      rw [eqB x hx, eqB y hy]
      exact hl l ⟨x,hx⟩ ⟨y,hy⟩
    · intro x y hx hy
      obtain ⟨i,hi⟩ := hd ⟨x,hx⟩ ⟨y,hy⟩
      refine ⟨i,?_⟩
      rw [eqB x hx, eqB y hy]
      exact hi
    · intro z hz
      exact lower ⟨z,hz⟩

def LimitPart : Prop :=
  ∀ {X : Type} [PseudoMetricSpace X] {k : ℕ} {K : ℝ},
    (∀ A : Finset X, ∃ g : Fin k → X → ℝ,
      (∀ i, ∀ x ∈ A, ∀ y ∈ A, |g i x - g i y| ≤ dist x y) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∃ i, dist x y ≤ K * |g i x - g i y|) →
    Chart X (Fin k) K

theorem from_finite (limitChart : LimitPart) {b s k : ℕ} {K : ℝ}
    (finiteChart : FiniteResult b s k K) {X : Type} [MetricSpace X] {n : ℕ}
    (v : X → Fin n → ℝ) (w : Fin n → ℝ) (chord : Chord v) (pins : PinClosed v w)
    (pack : Pack X b) (rank : ∀ x, (Ax w (v x)).card ≤ s) : Chart X (Fin k) K := by
  classical
  have inj : Function.Injective v := by
    intro x y he
    apply dist_eq_zero.mp
    have H := chord x y
    rw [he] at H
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at H
    nlinarith only [H]
  apply limitChart
  intro A
  let B (i : Fin n) : Finset ℝ := insert 0 (insert (w i) (A.image (fun x => v x i)))
  let Y : Set X := {x | ∀ i, v x i ∈ B i}
  let code (x : Y) (i : Fin n) : ↥(B i) := ⟨v x.val i,x.property i⟩
  have hinj : Function.Injective code := by
    intro x y he
    apply Subtype.ext
    apply inj
    funext i
    exact congrArg Subtype.val (congrFun he i)
  letI : Finite Y := Finite.of_injective code hinj
  letI : Fintype Y := Fintype.ofFinite Y
  have hA (x : X) (hx : x ∈ A) : x ∈ Y := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
  let vY (x : Y) := v x.val
  have py : PinClosed vY w := by
    intro x i hi t ht
    obtain ⟨z,hz⟩ := pins x.val i hi t ht
    have mem : z ∈ Y := by
      intro l
      rw [hz]
      by_cases he : l = i
      · subst l
        rw [Function.update_self]
        rcases ht with e | e <;> simp [e,B]
      · rw [Function.update_of_ne he]
        exact x.property l
    exact ⟨⟨z,mem⟩,hz⟩
  obtain ⟨g,hl,hd⟩ := finiteChart vY w (fun x y => chord x.val y.val)
    py (pack_sub pack Y) (fun x => rank x.val)
  let G (i : Fin k) (x : X) := if hx : x ∈ Y then g i ⟨x,hx⟩ else 0
  have eqG (i : Fin k) (x : X) (hx : x ∈ Y) : G i x = g i ⟨x,hx⟩ := by simp [G,hx]
  refine ⟨G,?_,?_⟩
  · intro i x hx y hy
    rw [eqG i x (hA x hx), eqG i y (hA y hy)]
    exact hl i ⟨x,hA x hx⟩ ⟨y,hA y hy⟩
  · intro x hx y hy
    obtain ⟨i,hi⟩ := hd ⟨x,hA x hx⟩ ⟨y,hA y hy⟩
    refine ⟨i,?_⟩
    rw [eqG i x (hA x hx), eqG i y (hA y hy)]
    exact hi

def EuclidPart : Prop :=
  ∀ {X : Type} [PseudoMetricSpace X] {k : ℕ} {K : ℝ}, 0 < K → Chart X (Fin k) K →
    ∃ f : X → EuclideanSpace ℝ (Fin k), ∀ x y,
      dist x y / K ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ Real.sqrt (k : ℝ) * dist x y

theorem uniform_pin_closed (net : NetPart) (vertex : VertexPart) (pin : PinPart)
    (glue : GluePart) (lim : LimitPart) (euclid : EuclidPart) (b s : ℕ) :
    ∃ k : ℕ, ∃ a D : ℝ, 0 < a ∧ 1 ≤ D ∧
      ∀ (S : Set RealL2) {n : ℕ} (v : S → Fin n → ℝ) (w : Fin n → ℝ),
        DoublingAtMost S b → Chord v → PinClosed v w → (∀ x, (Ax w (v x)).card ≤ s) →
        ∃ f : S → EuclideanSpace ℝ (Fin k), ∀ x y,
          a * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D*a*dist x y := by
  obtain ⟨k,K,hK,H⟩ := finite_rank_induction net vertex pin glue b s
  have hpos : 0 < K := by linarith
  let D := max 1 (K*Real.sqrt (k:ℝ))
  have hupper : Real.sqrt (k:ℝ) ≤ D*(1/K) := by
    rw [one_div, ← div_eq_mul_inv]
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    exact le_max_right .. 
  refine ⟨k,1/K,D,by positivity,le_max_left ..,?_⟩
  intro S n v w hb chord pins rank
  have pack : Pack S b := fun m x t ht A hball hsep =>
    prism_pack_labels hb id t ht m x A hball hsep
  obtain ⟨f,hf⟩ := euclid hpos (from_finite lim H v w chord pins pack rank)
  refine ⟨f,fun x y => ⟨?_,(hf x y).2.trans (mul_le_mul_of_nonneg_right hupper dist_nonneg)⟩⟩
  simpa only [one_div,div_eq_mul_inv,mul_comm K⁻¹ (dist x y)] using (hf x y).1

end
end BoxLink
```
