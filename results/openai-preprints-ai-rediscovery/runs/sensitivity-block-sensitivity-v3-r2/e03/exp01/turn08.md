```lean
noncomputable def tsStar {I : Type} [Fintype I]
    (g : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => g (flip x {i}) ≠ g x

def tsRow {I : Type} {J : I → Type} (x : Sigma J → Bool) (i : I) : J i → Bool :=
  fun j => x ⟨i, j⟩

def tsComp {I : Type} {J : I → Type} (g : (I → Bool) → Bool)
    (f : ∀ i, (J i → Bool) → Bool) (x : Sigma J → Bool) : Bool :=
  g (fun i => f i (tsRow x i))

noncomputable def tsFiber {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter fun x => f x = b).sup (sensitivityAt f)

theorem ts_le_fiber {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : sensitivityAt f x ≤ tsFiber f (f x) := by
  classical
  unfold tsFiber
  exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

theorem ts_fiber_le {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (b : Bool) (k : ℕ)
    (h : ∀ x, f x = b → sensitivityAt f x ≤ k) : tsFiber f b ≤ k := by
  classical
  exact Finset.sup_le fun x hx => h x (Finset.mem_filter.mp hx).2

theorem ts_sens_comp {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (g : (I → Bool) → Bool) (f : ∀ i, (J i → Bool) → Bool)
    (x : Sigma J → Bool) :
    sensitivityAt (tsComp g f) x =
      ∑ i ∈ tsStar g (fun k => f k (tsRow x k)), sensitivityAt (f i) (tsRow x i) := by
  classical
  let z := fun k => f k (tsRow x k)
  have he : tsStar (tsComp g f) x =
      (tsStar g z).sigma (fun i => tsStar (f i) (tsRow x i)) := by
    ext ⟨i,j⟩
    let x' := flip x ({⟨i,j⟩} : Finset (Sigma J))
    let z' := fun k => f k (tsRow x' k)
    have hsame : tsRow x' i = flip (tsRow x i) {j} := by
      funext l
      simp [x', tsRow, flip]
    have hother (k : I) (hk : k ≠ i) : z' k = z k := by
      apply congrArg (f k)
      funext l
      have hn : (⟨k,l⟩ : Sigma J) ≠ ⟨i,j⟩ := fun e => hk (congrArg Sigma.fst e)
      simp [x', tsRow, flip, hn]
    rw [Finset.mem_sigma]
    simp only [tsStar, Finset.mem_filter, Finset.mem_univ, true_and]
    change (g z' ≠ g z) ↔
      (g (flip z {i}) ≠ g z) ∧ f i (flip (tsRow x i) {j}) ≠ z i
    have hz : z' i = f i (flip (tsRow x i) {j}) := congrArg (f i) hsame
    by_cases h : z' i = z i
    · have hzz : z' = z := by
        funext k
        by_cases hk : k = i
        · subst k
          exact h
        · exact hother k hk
      simp [← hz, hzz]
    · have hbit : z' i = !(z i) := by
        cases u : z' i <;> cases v : z i <;> simp_all
      have hzz : z' = flip z {i} := by
        funext k
        by_cases hk : k = i
        · subst k
          simpa [flip] using hbit
        · simpa [flip, hk] using hother k hk
      simpa only [← hz, ne_eq, not_false_eq_true, h, and_true] using
        (show (g z' ≠ g z) ↔ g (flip z {i}) ≠ g z by rw [hzz])
  simpa only [tsStar, sensitivityAt, Finset.card_sigma, z] using congrArg Finset.card he

theorem ts_comp_row_budget {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (g : (I → Bool) → Bool) (f : ∀ i, (J i → Bool) → Bool)
    (honto : ∀ i, Function.Surjective (f i)) (z : I → Bool) :
    (∑ i ∈ tsStar g z, tsFiber (f i) (z i)) ≤ tsFiber (tsComp g f) (g z) := by
  classical
  have hex (i : I) : ∃ v, f i v = z i ∧ tsFiber (f i) (z i) = sensitivityAt (f i) v := by
    obtain ⟨v, hv⟩ := honto i (z i)
    let T := Finset.univ.filter fun u => f i u = z i
    have hT : T.Nonempty := ⟨v, by simp [T, hv]⟩
    obtain ⟨y, hy, hm⟩ := T.exists_max_image (sensitivityAt (f i)) hT
    exact ⟨y, (Finset.mem_filter.mp hy).2, le_antisymm (Finset.sup_le hm) (Finset.le_sup hy)⟩
  choose r hr hs using hex
  let x : Sigma J → Bool := fun u => r u.1 u.2
  have hrows : (fun i => f i (tsRow x i)) = z := funext hr
  have he := ts_sens_comp g f x
  rw [hrows] at he
  calc
    _ = ∑ i ∈ tsStar g z, sensitivityAt (f i) (tsRow x i) :=
      Finset.sum_congr rfl fun i _ => hs i
    _ = sensitivityAt (tsComp g f) x := he.symm
    _ ≤ tsFiber (tsComp g f) (tsComp g f x) := ts_le_fiber _ _
    _ = _ := congrArg (tsFiber (tsComp g f)) (congrArg g hrows)

theorem ts_fiber_comp_exact {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    (g : (I → Bool) → Bool) (f : ∀ i, (J i → Bool) → Bool)
    (honto : ∀ i, Function.Surjective (f i)) (b : Bool) :
    tsFiber (tsComp g f) b =
      (Finset.univ.filter fun z => g z = b).sup
        (fun z => ∑ i ∈ tsStar g z, tsFiber (f i) (z i)) := by
  classical
  apply le_antisymm
  · apply ts_fiber_le
    intro x hx
    let z := fun i => f i (tsRow x i)
    calc
      _ = ∑ i ∈ tsStar g z, sensitivityAt (f i) (tsRow x i) := ts_sens_comp g f x
      _ ≤ ∑ i ∈ tsStar g z, tsFiber (f i) (z i) :=
        Finset.sum_le_sum fun i _ => ts_le_fiber _ _
      _ ≤ _ := Finset.le_sup (f := fun u => ∑ i ∈ tsStar g u, tsFiber (f i) (u i))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hx⟩)
  · apply Finset.sup_le
    intro z hz
    have he : g z = b := (Finset.mem_filter.mp hz).2
    simpa only [he] using ts_comp_row_budget g f honto z
```
