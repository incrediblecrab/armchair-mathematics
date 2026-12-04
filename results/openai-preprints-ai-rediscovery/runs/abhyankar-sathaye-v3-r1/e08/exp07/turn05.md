```lean
namespace ReflectionSymbol

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev lower (W : ℤ → Submodule K V) (i : ℤ) : Submodule K (W i) :=
  (W (i - 1)).comap (W i).subtype

abbrev Layer (W : ℤ → Submodule K V) (i : ℤ) :=
  (W i) ⧸ lower W i

noncomputable def pieceMap (W : ℤ → Submodule K V) (f : V →ₗ[K] V) (i j : ℤ)
    (ht : ∀ x ∈ W i, f x ∈ W j) (hl : ∀ x ∈ W (i-1), f x ∈ W (j-1)) :
    Layer W i →ₗ[K] Layer W j := by
  let g : W i →ₗ[K] W j := LinearMap.codRestrict _ (f.comp (W i).subtype)
    (fun x => ht x x.property)
  exact (lower W i).mapQ (lower W j) g (fun x hx => hl x hx)

def Bounded (W : ℤ → Submodule K V) (f : V →ₗ[K] V) (d : ℤ) : Prop :=
  ∀ i x, x ∈ W i → f x ∈ W (i+d)

noncomputable def symbol (W : ℤ → Submodule K V) (f : V →ₗ[K] V)
    (d : ℤ) (hf : Bounded W f d) (i : ℤ) : Layer W i →ₗ[K] Layer W (i+d) :=
  pieceMap W f i (i+d) (hf i) (fun x hx => by
    rw [show i+d-1 = (i-1)+d by omega]
    exact hf _ _ hx)

noncomputable def symmetry (W : ℤ → Submodule K V) (s : V →ₗ[K] V)
    (hs : ∀ i x, x ∈ W i → s x ∈ W i) (i : ℤ) : Layer W i →ₗ[K] Layer W i :=
  pieceMap W s i i (hs i) (hs (i-1))

theorem symmetry_involutive (W : ℤ → Submodule K V) (s : V →ₗ[K] V)
    (hs : ∀ i x, x ∈ W i → s x ∈ W i) (hinv : Function.Involutive s) (i : ℤ) :
    Function.Involutive (symmetry W s hs i) := by
  intro u
  refine Submodule.Quotient.induction_on (lower W i) u ?_
  intro x
  apply congrArg (fun t : W i => (Submodule.Quotient.mk t : Layer W i))
  exact Subtype.ext (hinv (x : V))

theorem symbol_commutes (W : ℤ → Submodule K V) (f s : V →ₗ[K] V)
    (d : ℤ) (hf : Bounded W f d) (hs : ∀ i x, x ∈ W i → s x ∈ W i)
    (hcomm : ∀ x, s (f x) = f (s x)) (i : ℤ) :
    (symmetry W s hs (i+d)).comp (symbol W f d hf i) =
      (symbol W f d hf i).comp (symmetry W s hs i) := by
  apply LinearMap.ext
  intro u
  refine Submodule.Quotient.induction_on (lower W i) u ?_
  intro x
  apply congrArg (fun t : W (i+d) => (Submodule.Quotient.mk t : Layer W (i+d)))
  exact Subtype.ext (hcomm (x : V))

theorem all_symbols_zero_iff (W : ℤ → Submodule K V) (f : V →ₗ[K] V)
    (d : ℤ) (hf : Bounded W f d) :
    (∀ i, symbol W f d hf i = 0) ↔ Bounded W f (d-1) := by
  constructor
  · intro h i x hx
    let y : W (i+d) := ⟨f x, hf i x hx⟩
    have e := DFunLike.congr_fun (h i) (Submodule.Quotient.mk (⟨x,hx⟩ : W i))
    have he : (Submodule.Quotient.mk y : Layer W (i+d)) = 0 := e
    have hy : y ∈ lower W (i+d) := (Submodule.Quotient.mk_eq_zero (lower W (i+d))).mp he
    change f x ∈ W ((i+d)-1) at hy
    rwa [show i+(d-1) = (i+d)-1 by omega]
  · intro h i
    apply LinearMap.ext
    intro u
    refine Submodule.Quotient.induction_on (lower W i) u ?_
    intro x
    apply (Submodule.Quotient.mk_eq_zero (lower W (i+d))).2
    change f x ∈ W ((i+d)-1)
    rw [show (i+d)-1 = i+(d-1) by omega]
    exact h i x x.property

theorem exists_nonzero_symbol (W : ℤ → Submodule K V) (hW : Monotone W)
    (f : V →ₗ[K] V) (b : ℤ) (hb : Bounded W f b)
    {x : V} {i j : ℤ} (hx : x ∈ W i) (hsep : f x ∉ W j) :
    ∃ (d : ℤ) (hd : Bounded W f d) (m : ℤ), symbol W f d hd m ≠ 0 := by
  classical
  by_contra h
  have descend (d : ℤ) (hd : Bounded W f d) : Bounded W f (d-1) := by
    apply (all_symbols_zero_iff W f d hd).mp
    intro m
    by_contra hm
    exact h ⟨d, hd, m, hm⟩
  have bounds (n : ℕ) : Bounded W f (b - (n : ℤ)) := by
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      have e : b - (↑(n+1 : ℕ) : ℤ) = (b - (n : ℤ)) - 1 := by omega
      rw [e]
      exact descend _ ih
  let n := (i+b-j).toNat
  have hn : i + (b - (n : ℤ)) ≤ j := by dsimp [n]; omega
  exact hsep (hW hn (bounds n i x hx))

def landing (i d : ℤ) : ℕ → ℤ
  | 0 => i
  | n+1 => landing i d n + d

noncomputable def march (W : ℤ → Submodule K V) (f : V →ₗ[K] V)
    (d : ℤ) (hf : Bounded W f d) (i : ℤ) :
    (n : ℕ) → Layer W i →ₗ[K] Layer W (landing i d n)
  | 0 => LinearMap.id
  | n+1 => (symbol W f d hf (landing i d n)).comp (march W f d hf i n)

theorem march_on_representative (W : ℤ → Submodule K V) (f : V →ₗ[K] V)
    (d : ℤ) (hf : Bounded W f d) (i : ℤ) (x : W i) (n : ℕ) :
    ∃ y : W (landing i d n), (y : V) = f^[n] (x : V) ∧
      march W f d hf i n (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  induction n with
  | zero => exact ⟨x, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy, he⟩ := ih
    refine ⟨⟨f y, hf _ _ y.property⟩, ?_, ?_⟩
    · change f y = f^[n+1] (x : V)
      rw [Function.iterate_succ_apply', hy]
    · change symbol W f d hf _ (march W f d hf i n (Submodule.Quotient.mk x)) = _
      rw [he]
      rfl

theorem symbol_locally_nilpotent (W : ℤ → Submodule K V) (f : V →ₗ[K] V)
    (d : ℤ) (hf : Bounded W f d) (hnil : ∀ x : V, ∃ n : ℕ, f^[n] x = 0)
    (i : ℤ) (u : Layer W i) : ∃ n : ℕ, march W f d hf i n u = 0 := by
  refine Submodule.Quotient.induction_on (lower W i) u ?_
  intro x
  obtain ⟨n, hn⟩ := hnil x
  obtain ⟨y, hy, he⟩ := march_on_representative W f d hf i x n
  refine ⟨n, he.trans ((Submodule.Quotient.mk_eq_zero _).2 ?_)⟩
  change (y : V) ∈ W (landing i d n - 1)
  rw [hy, hn]
  exact Submodule.zero_mem _

end ReflectionSymbol
```
