```lean
namespace WeightedLND

inductive WMem (k : Type*) {A ι : Type*} [Field k] [CommRing A] [Algebra k A]
    (g : ι → A) (w : ι → ℕ) : ℤ → A → Prop where
  | zero (i : ℤ) : WMem k g w i 0
  | scalar (c : k) : WMem k g w 0 (algebraMap k A c)
  | gen (j : ι) : WMem k g w (w j : ℤ) (g j)
  | add {i : ℤ} {x y : A} :
      WMem k g w i x → WMem k g w i y → WMem k g w i (x + y)
  | mul {i j : ℤ} {x y : A} :
      WMem k g w i x → WMem k g w j y → WMem k g w (i + j) (x * y)
  | weaken {i j : ℤ} {x : A} : i ≤ j → WMem k g w i x → WMem k g w j x

variable (k : Type*) {A ι : Type*} [Field k] [CommRing A] [Algebra k A]
variable (g : ι → A) (w : ι → ℕ)

def level (i : ℤ) : Submodule k A where
  carrier := {x | WMem k g w i x}
  zero_mem' := WMem.zero i
  add_mem' := fun hx hy => WMem.add hx hy
  smul_mem' := fun c x hx => by
    change WMem k g w i (c • x)
    simpa only [Algebra.smul_def, zero_add] using
      (WMem.mul (WMem.scalar (g := g) (w := w) c) hx)

theorem level_neg (i : ℤ) (hi : i < 0) : level k g w i = ⊥ := by
  have aux {j : ℤ} {x : A} (h : WMem k g w j x) : j < 0 → x = 0 := by
    induction h with
    | zero i => intro _; rfl
    | scalar c => omega
    | gen j => omega
    | add hx hy ihx ihy =>
      intro h
      rw [ihx h, ihy h, add_zero]
    | @mul i j x y hx hy ihx ihy =>
      intro h
      by_cases h' : i < 0
      · rw [ihx h', zero_mul]
      · rw [ihy (by omega), mul_zero]
    | weaken hij hx ih =>
      intro h
      exact ih (by omega)
  apply le_antisymm _ bot_le
  intro x hx
  exact Submodule.mem_bot.mpr (aux hx hi)

theorem level_exhaustive (hg : Algebra.adjoin k (Set.range g) = ⊤) (x : A) :
    ∃ i : ℤ, x ∈ level k g w i := by
  have hx : x ∈ Algebra.adjoin k (Set.range g) := by rw [hg]; trivial
  change ∃ i : ℤ, WMem k g w i x
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact ⟨_, .gen j⟩
  | algebraMap c => exact ⟨0, .scalar c⟩
  | add a b ha hb ia ib =>
    obtain ⟨i, hi⟩ := ia
    obtain ⟨j, hj⟩ := ib
    exact ⟨max i j, .add (.weaken (le_max_left _ _) hi) (.weaken (le_max_right _ _) hj)⟩
  | mul a b ha hb ia ib =>
    obtain ⟨i, hi⟩ := ia
    obtain ⟨j, hj⟩ := ib
    exact ⟨i + j, .mul hi hj⟩

theorem shift_iff_generators (D : Derivation k A A) (s : ℤ) :
    (∀ (i : ℤ) (x : A), x ∈ level k g w i → D x ∈ level k g w (i + s)) ↔
      ∀ j, D (g j) ∈ level k g w ((w j : ℤ) + s) := by
  constructor
  · intro h j
    exact h _ _ (WMem.gen j)
  intro hg i x hx
  change WMem k g w i x at hx
  change WMem k g w (i + s) (D x)
  induction hx with
  | zero i => rw [map_zero]; exact .zero _
  | scalar c =>
    have h : D (algebraMap k A c) = 0 := by simp
    rw [h]
    exact .zero _
  | gen j => exact hg j
  | add hx hy ihx ihy =>
    rw [map_add]
    exact .add ihx ihy
  | @mul i j x y hx hy ihx ihy =>
    rw [D.leibniz]
    change WMem k g w (i + j + s) (x * D y + y * D x)
    apply WMem.add
    · simpa only [add_assoc] using WMem.mul hx ihy
    · simpa only [show j + (i + s) = i + j + s by omega] using WMem.mul hy ihx
  | weaken hij hx ih => exact .weaken (by omega) ih

theorem finite_shift [Fintype ι] (hg : Algebra.adjoin k (Set.range g) = ⊤)
    (D : Derivation k A A) :
    ∃ s : ℤ, ∀ (i : ℤ) (x : A), x ∈ level k g w i → D x ∈ level k g w (i + s) := by
  classical
  choose d hd using fun j => level_exhaustive k g w hg (D (g j))
  let S := Finset.univ.sup (fun j => (d j).toNat)
  refine ⟨(S : ℤ), (shift_iff_generators k g w D _).mpr ?_⟩
  intro j
  have h : (d j).toNat ≤ S :=
    Finset.le_sup (f := fun t => (d t).toNat) (Finset.mem_univ j)
  exact WMem.weaken (by omega) (hd j)

theorem quotient_generators {n : ℕ} (F : MvPolynomial (Fin n) ℂ) :
    Algebra.adjoin ℂ (Set.range (fun j : Fin n =>
      Ideal.Quotient.mkₐ ℂ (Ideal.span {F}) (MvPolynomial.X j))) = ⊤ := by
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
  let S := Algebra.adjoin ℂ (Set.range fun j : Fin n => q (MvPolynomial.X j))
  change S = ⊤
  apply top_unique
  intro y _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (Ideal.span {F}) y
  change q p ∈ S
  induction p using MvPolynomial.induction_on with
  | C c => exact (q.commutes c).symm ▸ S.algebraMap_mem c
  | add a b ha hb =>
    rw [map_add]
    exact S.add_mem ha hb
  | mul_X p j hp =>
    rw [map_mul]
    exact S.mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)

end WeightedLND
```
