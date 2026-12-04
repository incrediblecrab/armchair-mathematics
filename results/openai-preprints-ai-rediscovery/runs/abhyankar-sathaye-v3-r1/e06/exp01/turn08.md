```lean
namespace InitialProduct

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
variable (L : ℤ → Submodule k A)

abbrev lower (i : ℤ) : Submodule k (L i) := (L (i - 1)).comap (L i).subtype
abbrev Piece (i : ℤ) := (L i) ⧸ lower L i

variable (inc : Monotone L)
variable (prodL : ∀ {i j : ℤ} {x y : A}, x ∈ L i → y ∈ L j → x*y ∈ L (i+j))

def atLevel {i j d : ℤ} (h : i+j ≤ d) (x : L i) : L j →ₗ[k] L d where
  toFun y := ⟨x.1 * y.1, inc h (prodL x.property y.property)⟩
  map_add' y z := Subtype.ext (mul_add _ _ _)
  map_smul' c y := Subtype.ext (by
    change x.1 * (c • y.1) = c • (x.1 * y.1)
    simp only [Algebra.smul_def]
    ring)

def rightPiece {i j d : ℤ} (h : i+j ≤ d) (x : L i) : Piece L j →ₗ[k] Piece L d :=
  (lower L j).mapQ (lower L d) (atLevel L inc prodL h x) (by
    intro y hy
    change y.1 ∈ L (j-1) at hy
    change x.1*y.1 ∈ L (d-1)
    exact inc (show i + (j-1) ≤ d-1 by omega) (prodL x.property hy))

def leftLevel {i j d : ℤ} (h : i+j ≤ d) :
    L i →ₗ[k] (Piece L j →ₗ[k] Piece L d) where
  toFun := rightPiece L inc prodL h
  map_add' x x' := by
    apply LinearMap.ext
    intro z
    obtain ⟨y, rfl⟩ := (lower L j).mkQ_surjective z
    change (lower L d).mkQ (atLevel L inc prodL h (x+x') y) =
      (lower L d).mkQ (atLevel L inc prodL h x y) +
      (lower L d).mkQ (atLevel L inc prodL h x' y)
    rw [← map_add]
    apply congrArg (lower L d).mkQ
    exact Subtype.ext (add_mul _ _ _)
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    obtain ⟨y, rfl⟩ := (lower L j).mkQ_surjective z
    change (lower L d).mkQ (atLevel L inc prodL h (c • x) y) =
      c • (lower L d).mkQ (atLevel L inc prodL h x y)
    rw [← map_smul]
    apply congrArg (lower L d).mkQ
    apply Subtype.ext
    change (c • x.1) * y.1 = c • (x.1 * y.1)
    simp only [Algebra.smul_def, mul_assoc]

def pieceMul {i j d : ℤ} (h : i+j ≤ d) :
    Piece L i →ₗ[k] (Piece L j →ₗ[k] Piece L d) :=
  (lower L i).liftQ (leftLevel L inc prodL h) (by
    intro x hx
    change x.1 ∈ L (i-1) at hx
    change leftLevel L inc prodL h x = 0
    apply LinearMap.ext
    intro z
    obtain ⟨y, rfl⟩ := (lower L j).mkQ_surjective z
    change Submodule.Quotient.mk (p := lower L d) (atLevel L inc prodL h x y) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change x.1*y.1 ∈ L (d-1)
    exact inc (show i-1+j ≤ d-1 by omega) (prodL hx y.property))

variable (D : Derivation k A A) (s : ℤ)
variable (shift : ∀ (i : ℤ) (x : A), x ∈ L i → D x ∈ L (i+s))

def diffLevel (i : ℤ) : L i →ₗ[k] L (i+s) :=
  (D.toLinearMap.comp (L i).subtype).codRestrict _ (fun x => shift i x x.property)

def diffPiece (i : ℤ) : Piece L i →ₗ[k] Piece L (i+s) :=
  (lower L i).mapQ (lower L (i+s)) (diffLevel L D s shift i) (by
    intro x hx
    change x.1 ∈ L (i-1) at hx
    change D x.1 ∈ L (i+s-1)
    simpa only [show i-1+s = i+s-1 by omega] using shift (i-1) x hx)

theorem graded_leibniz (i j : ℤ) (u : Piece L i) (v : Piece L j) :
    diffPiece L D s shift (i+j) (pieceMul L inc prodL le_rfl u v) =
      pieceMul L inc prodL (d := i+j+s) (by omega) (diffPiece L D s shift i u) v +
      pieceMul L inc prodL (d := i+j+s) (by omega) u (diffPiece L D s shift j v) := by
  obtain ⟨x, rfl⟩ := (lower L i).mkQ_surjective u
  obtain ⟨y, rfl⟩ := (lower L j).mkQ_surjective v
  change (lower L (i+j+s)).mkQ (diffLevel L D s shift (i+j) (atLevel L inc prodL le_rfl x y)) =
    (lower L (i+j+s)).mkQ (atLevel L inc prodL (by omega) (diffLevel L D s shift i x) y) +
    (lower L (i+j+s)).mkQ (atLevel L inc prodL (by omega) x (diffLevel L D s shift j y))
  rw [← map_add]
  apply congrArg (lower L (i+j+s)).mkQ
  apply Subtype.ext
  change D (x.1*y.1) = D x.1 * y.1 + x.1 * D y.1
  rw [D.leibniz]
  change x.1 * D y.1 + y.1 * D x.1 = D x.1 * y.1 + x.1 * D y.1
  ring

end InitialProduct
```
