```lean
theorem hc_image_of_agree_off {V : Type} [DecidableEq V] (A : Finset V)
    (p q : Equiv.Perm V) (h : ∀ i ∉ A, p i = q i) :
    A.image p = A.image q := by
  have sub : ∀ u v : Equiv.Perm V, (∀ i ∉ A, u i = v i) → A.image u ⊆ A.image v := by
    intro u v huv y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨v.symm (u i), ?_, v.apply_symm_apply _⟩
    by_contra hn
    have he := u.injective ((huv _ hn).trans (v.apply_symm_apply (u i)))
    exact hn (by rw [he]; exact hi)
  exact le_antisymm (sub p q h) (sub q p fun i hi => (h i hi).symm)

noncomputable def hcCutMatrix {V : Type} [Fintype V] [DecidableEq V]
    (K : Type) [Field K] (A : Finset V) :
    Matrix (A → V) ({i : V // i ∉ A} → V) K := by
  classical
  exact fun r c => if ∃ p : Equiv.Perm V, (∀ i j, p.SameCycle i j) ∧
    (∀ i : A, p i = r i) ∧ (∀ i : {i : V // i ∉ A}, p i = c i) then 1 else 0

theorem hcCutMinor {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    (K : Type) [Field K] (A : Finset V) (p : I → Equiv.Perm V)
    (hcycle : ∀ t i j, (p t).SameCycle i j)
    (hinj : Function.Injective (fun t => A.image (p t))) :
    (hcCutMatrix K A).submatrix (fun t (i : A) => p t i)
      (fun t (i : {i : V // i ∉ A}) => p t i) = (1 : Matrix I I K) := by
  classical
  ext s t
  simp only [Matrix.submatrix_apply, Matrix.one_apply, hcCutMatrix]
  by_cases h : s = t
  · subst t
    have yes : ∃ q : Equiv.Perm V, (∀ i j, q.SameCycle i j) ∧
        (∀ i : A, q i = p s i) ∧ (∀ i : {i : V // i ∉ A}, q i = p s i) :=
      ⟨p s, hcycle s, fun _ => rfl, fun _ => rfl⟩
    simp only [if_pos yes] <;> simp
  · have no : ¬ ∃ q : Equiv.Perm V, (∀ i j, q.SameCycle i j) ∧
        (∀ i : A, q i = p s i) ∧ (∀ i : {i : V // i ∉ A}, q i = p t i) := by
      rintro ⟨q, _, hr, hc⟩
      apply h
      apply hinj
      calc
        A.image (p s) = A.image q := Finset.image_congr fun i hi => (hr ⟨i, hi⟩).symm
        _ = A.image (p t) := hc_image_of_agree_off A q (p t) fun i hi => hc ⟨i, hi⟩
    simp only [if_neg no, if_neg h]

theorem hcCutRankOfImages {V : Type} [Fintype V] [DecidableEq V]
    (K : Type) [Field K] (A : Finset V)
    (realize : ∀ S : Finset V, S.card = A.card → S ≠ A →
      ∃ p : Equiv.Perm V, (∀ i j, p.SameCycle i j) ∧ A.image p = S) :
    (Fintype.card V).choose A.card - 1 ≤ (hcCutMatrix K A).rank := by
  classical
  let T := ((Finset.univ : Finset V).powersetCard A.card).erase A
  have hw (s : T) : ∃ p : Equiv.Perm V, (∀ i j, p.SameCycle i j) ∧ A.image p = s.val := by
    have h := Finset.mem_erase.mp s.property
    exact realize s.val (Finset.mem_powersetCard.mp h.2).2 h.1
  choose p hp he using hw
  have hi : Function.Injective (fun s => A.image (p s)) := by
    intro s t h
    exact Subtype.ext ((he s).symm.trans (h.trans (he t)))
  have hminor := hcCutMinor K A p hp hi
  have hr := Matrix.rank_submatrix_le (hcCutMatrix K A)
    (fun s (i : A) => p s i) (fun s (i : {i : V // i ∉ A}) => p s i)
  rw [hminor, Matrix.rank_one, Fintype.card_coe] at hr
  have hA : A ∈ (Finset.univ : Finset V).powersetCard A.card := by
    simp [Finset.mem_powersetCard]
  simpa only [T, Finset.card_erase_of_mem hA, Finset.card_powersetCard, Finset.card_univ] using hr

theorem hcSwapBridge {V : Type} [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (i j : V) (hsep : ¬ p.SameCycle i j) :
    (p * Equiv.swap i j).SameCycle i j := by
  classical
  let q := p * Equiv.swap i j
  change q.SameCycle i j
  by_contra hn
  have qi : q i = p j := by simp [q]
  have qoth (x : V) (hi : x ≠ i) (hj : x ≠ j) : q x = p x := by
    simp [q, Equiv.swap_apply_of_ne_of_ne hi hj]
  let T := Finset.univ.filter fun x : V => p.SameCycle i x ∧ q.SameCycle i x
  have mem (x : V) : x ∈ T ↔ p.SameCycle i x ∧ q.SameCycle i x := by simp [T]
  have sub : T ⊆ T.image q := by
    intro y hy
    let x := q.symm y
    have hxy : q x = y := q.apply_symm_apply _
    obtain ⟨hpy, hqy⟩ := (mem y).mp hy
    have hqx : q.SameCycle i x := Equiv.Perm.sameCycle_apply_right.mp (by
      rw [hxy]; exact hqy)
    have hxi : x ≠ i := by
      intro hx
      have hjy : p j = y := qi.symm.trans ((congrArg q hx.symm).trans hxy)
      apply hsep
      apply Equiv.Perm.sameCycle_apply_right.mp
      rw [hjy]
      exact hpy
    have hxj : x ≠ j := fun hx => hn (hx ▸ hqx)
    refine Finset.mem_image.mpr ⟨x, (mem x).mpr ⟨?_, hqx⟩, hxy⟩
    apply Equiv.Perm.sameCycle_apply_right.mp
    rw [← qoth x hxi hxj, hxy]
    exact hpy
  have eqT := Finset.eq_of_subset_of_card_le sub (Finset.card_image_of_injective T q.injective).le
  have hii : i ∈ T := (mem i).mpr ⟨(rfl : i = i).sameCycle p, (rfl : i = i).sameCycle q⟩
  have hi' : q i ∈ T := eqT ▸ Finset.mem_image_of_mem q hii
  have hp := ((mem _).mp hi').1
  rw [qi] at hp
  exact hsep (Equiv.Perm.sameCycle_apply_right.mp hp)

theorem hcSwapCoarsens {V : Type} [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (i j : V) (hsep : ¬ p.SameCycle i j) :
    ∀ x y, p.SameCycle x y → (p * Equiv.swap i j).SameCycle x y := by
  classical
  let q := p * Equiv.swap i j
  have h : q.SameCycle i j := hcSwapBridge p i j hsep
  have step (x : V) : q.SameCycle x (p x) := by
    by_cases hi : x = i
    · subst x
      simpa [q] using h.apply_right
    by_cases hj : x = j
    · subst x
      simpa [q] using h.symm.apply_right
    have hxx : q.SameCycle x x := (rfl : x = x).sameCycle _
    simpa [q, Equiv.swap_apply_of_ne_of_ne hi hj] using hxx.apply_right
  have reach (n : ℕ) (x : V) : q.SameCycle x ((p ^ n) x) := by
    induction n with
    | zero => simpa using (rfl : x = x).sameCycle q
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (step _)
  intro x y hxy
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  exact hn ▸ reach n x

theorem hcStartPerm {V : Type} [Fintype V] [DecidableEq V]
    (A S : Finset V) (hcard : S.card = A.card) :
    ∃ p : Equiv.Perm V, ∀ x, p x ∈ S ↔ x ∈ A := by
  classical
  let e : A ≃ S := Fintype.equivOfCardEq (by simpa using hcard.symm)
  let d : {x : V // x ∉ A} ≃ {x : V // x ∉ S} := Fintype.equivOfCardEq (by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard])
  let a := Equiv.sumCompl (fun x : V => x ∈ A)
  let s := Equiv.sumCompl (fun x : V => x ∈ S)
  refine ⟨(a.symm.trans (Equiv.sumCongr e d)).trans s, ?_⟩
  intro x
  change s ((Equiv.sumCongr e d) (a.symm x)) ∈ S ↔ x ∈ A
  by_cases hx : x ∈ A
  · refine iff_of_true ?_ hx
    have ha : a.symm x = Sum.inl ⟨x, hx⟩ := Equiv.sumCompl_symm_apply_of_pos hx
    rw [ha]
    exact (e ⟨x,hx⟩).property
  · refine iff_of_false ?_ hx
    have ha : a.symm x = Sum.inr ⟨x, hx⟩ := Equiv.sumCompl_symm_apply_of_neg hx
    rw [ha]
    exact (d ⟨x,hx⟩).property

theorem hcRealizeImage {V : Type} [Fintype V] [DecidableEq V]
    (A S : Finset V) (hcard : S.card = A.card) (hne : S ≠ A) :
    ∃ p : Equiv.Perm V, (∀ i j, p.SameCycle i j) ∧ A.image p = S := by
  classical
  let G := Finset.univ.filter fun p : Equiv.Perm V => ∀ x, p x ∈ S ↔ x ∈ A
  let T := fun p : Equiv.Perm V =>
    Finset.univ.filter fun z : V × V => p.SameCycle z.1 z.2
  have hg (p : Equiv.Perm V) : p ∈ G ↔ ∀ x, p x ∈ S ↔ x ∈ A := by simp [G]
  have ht (p : Equiv.Perm V) (x y : V) : (x,y) ∈ T p ↔ p.SameCycle x y := by simp [T]
  obtain ⟨p₀, hp₀⟩ := hcStartPerm A S hcard
  obtain ⟨p, hpG, hmax⟩ := G.exists_max_image (fun u => (T u).card) ⟨p₀, (hg _).mpr hp₀⟩
  have hp := (hg _).mp hpG
  have together (i j : V) (hij : i ∈ A ↔ j ∈ A) : p.SameCycle i j := by
    by_contra hsep
    let q := p * Equiv.swap i j
    have hq : q ∈ G := by
      apply (hg q).mpr
      intro x
      by_cases hi : x = i
      · subst x
        simpa [q] using (hp j).trans hij.symm
      by_cases hj : x = j
      · subst x
        simpa [q] using (hp i).trans hij
      simpa [q, Equiv.swap_apply_of_ne_of_ne hi hj] using hp x
    have sub : T p ⊆ T q := by
      rintro ⟨x,y⟩ hxy
      exact (ht q x y).mpr (hcSwapCoarsens p i j hsep x y ((ht p x y).mp hxy))
    have diff : T p ≠ T q := by
      intro he
      have hqij := (ht q i j).mpr (hcSwapBridge p i j hsep)
      rw [← he] at hqij
      exact hsep ((ht p i j).mp hqij)
    exact (Nat.not_lt_of_ge (hmax q hq)) (Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨sub, diff⟩))
  obtain ⟨y, hyS, hyA⟩ : ∃ y ∈ S, y ∉ A := by
    by_contra! h
    exact hne (Finset.eq_of_subset_of_card_le h hcard.ge)
  let u := p.symm y
  have huy : p u = y := p.apply_symm_apply _
  have hu : u ∈ A := (hp u).mp (huy.symm ▸ hyS)
  have link : p.SameCycle u y := huy ▸ ((rfl : u = u).sameCycle p).apply_right
  have allTo (x : V) : p.SameCycle x y := by
    by_cases hx : x ∈ A
    · exact (together x u (iff_of_true hx hu)).trans link
    · exact together x y (iff_of_false hx hyA)
  refine ⟨p, fun i j => (allTo i).trans (allTo j).symm, ?_⟩
  ext z
  constructor
  · rintro hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact (hp x).mpr hx
  · intro hz
    refine Finset.mem_image.mpr ⟨p.symm z, (hp _).mp ?_, p.apply_symm_apply _⟩
    simpa using hz

theorem hcCutRank {V : Type} [Fintype V] [DecidableEq V]
    (K : Type) [Field K] (A : Finset V) :
    (Fintype.card V).choose A.card - 1 ≤ (hcCutMatrix K A).rank :=
  hcCutRankOfImages K A (hcRealizeImage A)

noncomputable def hcPoly (V K : Type) [Fintype V] [Field K] : MvPolynomial (V × V) K := by
  classical
  exact ∑ p ∈ (Finset.univ.filter fun p : Equiv.Perm V => ∀ i j, p.SameCycle i j),
    ∏ i : V, X (i, p i)

def hcJoin {V : Type} [DecidableEq V] (A : Finset V) (r : A → V)
    (c : {i : V // i ∉ A} → V) (i : V) : V :=
  if hi : i ∈ A then r ⟨i, hi⟩ else c ⟨i, hi⟩

def hcHot {U V : Type} [DecidableEq V] (K : Type) [Field K] (f : U → V) (z : U × V) : K :=
  if z.2 = f z.1 then 1 else 0

theorem hcCutEval {V : Type} [Fintype V] [DecidableEq V]
    (K : Type) [Field K] (A : Finset V) (r : A → V) (c : {i : V // i ∉ A} → V) :
    MvPolynomial.eval (hcHot K (hcJoin A r c)) (hcPoly V K) = hcCutMatrix K A r c := by
  classical
  let f := hcJoin A r c
  let H := Finset.univ.filter fun p : Equiv.Perm V => ∀ i j, p.SameCycle i j
  have agree (p : Equiv.Perm V) : (∀ i, p i = f i) ↔
      (∀ i : A, p i = r i) ∧ (∀ i : {i : V // i ∉ A}, p i = c i) := by
    constructor
    · intro h
      exact ⟨fun i => by simpa [f, hcJoin, i.property] using h i,
        fun i => by simpa [f, hcJoin, i.property] using h i⟩
    · rintro ⟨hr, hc⟩ i
      by_cases hi : i ∈ A
      · simpa [f, hcJoin, hi] using hr ⟨i, hi⟩
      · simpa [f, hcJoin, hi] using hc ⟨i, hi⟩
  have each (p : Equiv.Perm V) :
      MvPolynomial.eval (hcHot K f) (∏ i : V, (X (i, p i) : MvPolynomial (V × V) K)) =
        if ∀ i, p i = f i then 1 else 0 := by
    rw [map_prod]
    by_cases hp : ∀ i, p i = f i
    · simp [hcHot, hp]
    · rw [if_neg hp]
      obtain ⟨i, hi⟩ := Classical.not_forall.mp hp
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hcHot, hi])
  change MvPolynomial.eval (hcHot K f)
    (∑ p ∈ H, ∏ i : V, (X (i, p i) : MvPolynomial (V × V) K)) =
      if ∃ p : Equiv.Perm V, (∀ i j, p.SameCycle i j) ∧
        (∀ i : A, p i = r i) ∧ (∀ i : {i : V // i ∉ A}, p i = c i) then 1 else 0
  rw [map_sum]
  simp_rw [each]
  by_cases hex : ∃ p : Equiv.Perm V, (∀ i j, p.SameCycle i j) ∧
      (∀ i : A, p i = r i) ∧ (∀ i : {i : V // i ∉ A}, p i = c i)
  · rw [if_pos hex]
    obtain ⟨p, hp, hr, hc⟩ := hex
    have he := (agree p).mpr ⟨hr,hc⟩
    rw [Finset.sum_eq_single p]
    · exact if_pos he
    · intro q _ hqp
      apply if_neg
      intro hq
      exact hqp (Equiv.ext fun i => (hq i).trans (he i).symm)
    · intro hn
      exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
  · rw [if_neg hex]
    apply Finset.sum_eq_zero
    intro q hq
    apply if_neg
    intro hqf
    exact hex ⟨q, (Finset.mem_filter.mp hq).2, (agree q).mp hqf⟩

theorem hcEvalRename {U V K : Type} [Field K] (g : U → V) (a : V → K) (b : U → K)
    (h : ∀ u, a (g u) = b u) (p : MvPolynomial U K) :
    MvPolynomial.eval a (rename g p) = MvPolynomial.eval b p := by
  induction p using MvPolynomial.induction_on <;> simp_all

theorem hcSeparatedWidth {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    (K : Type) [Field K] (A : Finset V)
    (L : W → MvPolynomial (A × V) K)
    (R : W → MvPolynomial ({i : V // i ∉ A} × V) K)
    (h : hcPoly V K = ∑ w : W,
      rename (fun z : A × V => ((z.1 : V), z.2)) (L w) *
      rename (fun z : {i : V // i ∉ A} × V => ((z.1 : V), z.2)) (R w)) :
    (Fintype.card V).choose A.card - 1 ≤ Fintype.card W := by
  classical
  let B := {i : V // i ∉ A}
  let l : Matrix (A → V) W K := fun r w => MvPolynomial.eval (hcHot K r) (L w)
  let t : Matrix W (B → V) K := fun w c => MvPolynomial.eval (hcHot K c) (R w)
  have factor : hcCutMatrix K A = l * t := by
    ext r c
    rw [← hcCutEval, h, map_sum, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro w _
    rw [map_mul]
    apply congrArg₂ (· * ·)
    · apply hcEvalRename
      rintro ⟨i,j⟩
      simp [hcHot, hcJoin, i.property]
    · apply hcEvalRename
      rintro ⟨i,j⟩
      simp [hcHot, hcJoin, i.property]
  have lower := hcCutRank K A
  rw [factor] at lower
  exact lower.trans ((Matrix.rank_mul_le_left l t).trans (Matrix.rank_le_card_width l))
```
