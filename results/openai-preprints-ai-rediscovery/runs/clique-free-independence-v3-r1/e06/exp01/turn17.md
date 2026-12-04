```lean
namespace AffineExchange

abbrev Vertex (F : Type*) := (F × F) ⊕ (F × F × Bool)
variable {F : Type*} [Field F]

def incidence (u : F × F) (l : F × F × Bool) : Prop :=
  u.2 = l.1 * u.1 + l.2.1

def relation : Vertex F → Vertex F → Prop
  | .inl _, .inl _ => False
  | .inl u, .inr l => incidence u l
  | .inr l, .inl u => incidence u l
  | .inr k, .inr l => k.1 = l.1 ∧ k.2.2 ≠ l.2.2

def graph (F : Type*) [Field F] : SimpleGraph (Vertex F) where
  Adj := relation
  symm := by
    constructor
    intro x y h
    cases x <;> cases y <;> simp only [relation] at *
    all_goals first | assumption | exact ⟨h.1.symm, Ne.symm h.2⟩
  loopless := by
    constructor
    intro x
    cases x <;> simp [relation]

def marked (sign : F → Bool) (l : F × F) : Vertex F :=
  .inr (l.1, l.2, sign l.1)

theorem marked_inj (sign : F → Bool) : Function.Injective (marked sign) := by
  rintro ⟨s,t⟩ ⟨j,w⟩ he
  simp [marked] at he
  exact Prod.ext he.1 he.2.1

theorem uniform_sign {I : Finset (Vertex F)}
    (hi : (graph F).IsIndepSet (I : Set (Vertex F))) :
    ∃ sign : F → Bool, ∀ s t : F, ∀ a : Bool, Sum.inr (s,t,a) ∈ I → a = sign s := by
  classical
  let sign : F → Bool := fun s => decide (∃ t : F, Sum.inr (s,t,true) ∈ I)
  refine ⟨sign, ?_⟩
  intro s t a ha
  cases a with
  | true =>
    have h : ∃ t : F, Sum.inr (s,t,true) ∈ I := ⟨t,ha⟩
    simp [sign,h]
  | false =>
    have h : ¬∃ w : F, Sum.inr (s,w,true) ∈ I := by
      rintro ⟨w, hw⟩
      have hedge : (graph F).Adj (.inr (s,t,false)) (.inr (s,w,true)) :=
        ⟨rfl, by change false ≠ true; decide⟩
      exact hi ha hw ((graph F).ne_of_adj hedge) hedge
    simp [sign,h]

variable [Fintype F]

noncomputable def pointsOn (I : Finset (Vertex F)) : Finset (F × F) := by
  classical
  exact Finset.univ.filter (fun u => Sum.inl u ∈ I)

noncomputable def linesOn (I : Finset (Vertex F)) (sign : F → Bool) : Finset (F × F) := by
  classical
  exact Finset.univ.filter (fun l => marked sign l ∈ I)

theorem mem_pointsOn {I : Finset (Vertex F)} {u : F × F} :
    u ∈ pointsOn I ↔ Sum.inl u ∈ I := by classical simp [pointsOn]

theorem mem_linesOn {I : Finset (Vertex F)} {sign : F → Bool} {l : F × F} :
    l ∈ linesOn I sign ↔ marked sign l ∈ I := by classical simp [linesOn]

theorem pure_available {W : Finset (Vertex F)} (sign : F → Bool) :
    ∃ J ⊆ W, (graph F).IsIndepSet (J : Set (Vertex F)) ∧ J.card = (linesOn W sign).card := by
  classical
  refine ⟨(linesOn W sign).image (marked sign), ?_, ?_, Finset.card_image_of_injective _ (marked_inj sign)⟩
  · intro y hy
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hy
    exact mem_linesOn.mp hl
  · intro x hx y hy _ hxy
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
    change l.1 = k.1 ∧ sign l.1 ≠ sign k.1 at hxy
    exact hxy.2 (congrArg sign hxy.1)

theorem sampled_split {W I : Finset (Vertex F)} (hIW : I ⊆ W)
    (hi : (graph F).IsIndepSet (I : Set (Vertex F))) :
    ∃ sign : F → Bool, I.card = (pointsOn I).card + (linesOn I sign).card ∧
      linesOn I sign ⊆ linesOn W sign ∧
      ∀ u ∈ pointsOn I, ∀ l ∈ linesOn I sign, u.2 ≠ l.1*u.1+l.2 := by
  classical
  obtain ⟨sign,hsg⟩ := uniform_sign hi
  let P : F × F → Vertex F := Sum.inl
  have he : I = (pointsOn I).image P ∪ (linesOn I sign).image (marked sign) := by
    ext x
    constructor
    · intro hx
      cases x with
      | inl u =>
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u,mem_pointsOn.mpr hx,rfl⟩)
      | inr l =>
        obtain ⟨s,t,a⟩ := l
        obtain rfl := (hsg s t a hx).symm
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(s,t),mem_linesOn.mpr hx,rfl⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hp | hl
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
        exact mem_pointsOn.mp hu
      · obtain ⟨l,hl',rfl⟩ := Finset.mem_image.mp hl
        exact mem_linesOn.mp hl'
  have hd : Disjoint ((pointsOn I).image P) ((linesOn I sign).image (marked sign)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l,_,he⟩ := Finset.mem_image.mp hy
    cases he
  refine ⟨sign, ?_, fun l hl => mem_linesOn.mpr (hIW (mem_linesOn.mp hl)), ?_⟩
  · calc
      I.card = _ := congrArg Finset.card he
      _ = _ := by rw [Finset.card_union_of_disjoint hd,
        Finset.card_image_of_injective _ (show Function.Injective P from Sum.inl_injective),
        Finset.card_image_of_injective _ (marked_inj sign)]
  · intro u hu l hl heq
    have hedge : (graph F).Adj (.inl u) (marked sign l) := heq
    exact hi (mem_pointsOn.mp hu) (mem_linesOn.mp hl) ((graph F).ne_of_adj hedge) hedge

noncomputable def hitLines (T L : Finset (F × F)) : Finset (F × F) := by
  classical
  exact L.filter (fun l => ∃ u ∈ T, u.2 = l.1*u.1+l.2)

theorem exchange_pure_phase_gap {b t z m a : ℝ} (hb : 0 < b) (hz : 0 ≤ z)
    (ht : 4*b ≤ t) (hmiss : z*t ≤ b^2*(b-1)) (hpoints : t ≤ a)
    (hgap : a + 4*b < m) (hm : b^2/2 ≤ m) : t + z < m := by
  by_cases h : t ≤ b^2/4
  · have hlt : z < b^2/4 := by
      by_contra! hbad
      have hh := mul_le_mul hbad ht (by linarith : 0 ≤ 4*b) hz
      nlinarith [sq_pos_of_pos hb]
    linarith
  · have hlt : z < 4*b := by
      by_contra! hbad
      have hh := mul_le_mul hbad (le_of_not_ge h) (by positivity : 0 ≤ b^2/4) hz
      nlinarith [sq_pos_of_pos hb]
    linarith

theorem sampled_purity_certificate {W I : Finset (Vertex F)} (hIW : I ⊆ W)
    (hi : (graph F).IsIndepSet (I : Set (Vertex F)))
    (hopt : ∀ J ⊆ W, (graph F).IsIndepSet (J : Set (Vertex F)) → J.card ≤ I.card)
    (b : ℝ) (hb : 0 < b) (σ : F → Bool)
    (hgap : ((pointsOn W).card : ℝ) + 4*b < (linesOn W σ).card)
    (hm : b^2/2 ≤ ((linesOn W σ).card : ℝ))
    (hsmall : ∀ T ⊆ pointsOn W, T.Nonempty → (T.card : ℝ) < 4*b →
      ∀ sign : F → Bool, T.card < (hitLines T (linesOn W sign)).card)
    (hmiss : ∀ T Z : Finset (F × F), T.Nonempty →
      (∀ u ∈ T, ∀ l ∈ Z, u.2 ≠ l.1*u.1+l.2) →
      (Z.card : ℝ) * T.card ≤ b^2*(b-1)) :
    pointsOn I = ∅ := by
  classical
  by_contra hn
  have hne := Finset.nonempty_iff_ne_empty.mpr hn
  obtain ⟨sign, hc, hsub, havoid⟩ := sampled_split hIW hi
  have hT : pointsOn I ⊆ pointsOn W := fun u hu => mem_pointsOn.mpr (hIW (mem_pointsOn.mp hu))
  have hdom (s : F → Bool) : (linesOn W s).card ≤ I.card := by
    obtain ⟨J,hJW,hJi,hJc⟩ := pure_available (W := W) s
    exact hJc ▸ hopt J hJW hJi
  by_cases hs : ((pointsOn I).card : ℝ) < 4*b
  · let H := hitLines (pointsOn I) (linesOn W sign)
    have hex : (pointsOn I).card < H.card := hsmall _ hT hne hs sign
    have hd : Disjoint H (linesOn I sign) := by
      apply Finset.disjoint_left.mpr
      intro l hl hl'
      obtain ⟨_,u,hu,he⟩ := Finset.mem_filter.mp hl
      exact havoid u hu l hl' he
    have hHU : H ∪ linesOn I sign ⊆ linesOn W sign :=
      Finset.union_subset (fun l hl => (Finset.mem_filter.mp hl).1) hsub
    have hcount := Finset.card_le_card hHU
    rw [Finset.card_union_of_disjoint hd] at hcount
    have := hdom sign
    omega
  · have hlt := exchange_pure_phase_gap hb (Nat.cast_nonneg (linesOn I sign).card)
      (le_of_not_gt hs) (hmiss _ _ hne havoid)
      (show ((pointsOn I).card : ℝ) ≤ (pointsOn W).card by exact_mod_cast Finset.card_le_card hT)
      hgap hm
    have hnat : (pointsOn I).card + (linesOn I sign).card < (linesOn W σ).card := by
      exact_mod_cast hlt
    have := hdom σ
    omega

end AffineExchange
```
