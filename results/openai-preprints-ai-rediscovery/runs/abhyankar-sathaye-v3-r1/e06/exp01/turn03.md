```lean
namespace InitialLND

variable {k A : Type*} [Field k] [AddCommGroup A] [Module k A]

abbrev lower (L : ℤ → Submodule k A) (i : ℤ) : Submodule k (L i) :=
  (L (i - 1)).comap (L i).subtype

abbrev Piece (L : ℤ → Submodule k A) (i : ℤ) := (L i) ⧸ lower L i

def Shift (L : ℤ → Submodule k A) (D : A →ₗ[k] A) (s : ℤ) : Prop :=
  ∀ (i : ℤ) (x : A), x ∈ L i → D x ∈ L (i + s)

variable (L : ℤ → Submodule k A) (D : A →ₗ[k] A)

theorem exists_least_shift
    (hexh : ∀ x : A, ∃ i : ℤ, x ∈ L i)
    (hneg : ∀ i : ℤ, i < 0 → L i = ⊥)
    (hnz : ∃ x : A, D x ≠ 0)
    (hbdd : ∃ t : ℤ, Shift L D t) :
    ∃ s : ℤ, Shift L D s ∧ ¬ Shift L D (s - 1) := by
  classical
  obtain ⟨x, hx⟩ := hnz
  obtain ⟨i, hi⟩ := hexh x
  have bound (t : ℤ) (ht : Shift L D t) : 0 ≤ i + t := by
    by_contra! h
    have hm := ht i x hi
    rw [hneg _ h, Submodule.mem_bot] at hm
    exact hx hm
  let Q (n : ℕ) := Shift L D ((n : ℤ) - i)
  obtain ⟨t, ht⟩ := hbdd
  have ex : ∃ n : ℕ, Q n := by
    have hb := bound t ht
    have he : ((i + t).toNat : ℤ) - i = t := by omega
    exact ⟨(i + t).toNat, show Shift L D _ from he.symm ▸ ht⟩
  let N := Nat.find ex
  have hN : Q N := Nat.find_spec ex
  refine ⟨(N : ℤ) - i, hN, ?_⟩
  intro hprev
  have hb := bound _ hprev
  have he : ((N - 1 : ℕ) : ℤ) - i = (N : ℤ) - i - 1 := by omega
  have hQ : Q (N - 1) := by
    change Shift L D (((N - 1 : ℕ) : ℤ) - i)
    rwa [he]
  have hmin : N ≤ N - 1 := Nat.find_min' ex hQ
  omega

variable (s : ℤ)

def onLevel (hs : Shift L D s) (i : ℤ) : L i →ₗ[k] L (i + s) :=
  (D.comp (L i).subtype).codRestrict _ (fun x => hs i x x.property)

def onPiece (hs : Shift L D s) (i : ℤ) : Piece L i →ₗ[k] Piece L (i + s) :=
  (lower L i).mapQ (lower L (i + s)) (onLevel L D s hs i) (by
    intro x hx
    change (x : A) ∈ L (i - 1) at hx
    change D (x : A) ∈ L (i + s - 1)
    simpa only [show i - 1 + s = i + s - 1 by omega] using hs (i - 1) x hx)

theorem onPiece_mk (hs : Shift L D s) (i : ℤ) (x : L i) :
    onPiece L D s hs i ((lower L i).mkQ x) =
      (lower L (i + s)).mkQ (onLevel L D s hs i x) := rfl

theorem onPiece_nonzero (hs : Shift L D s) (hmin : ¬ Shift L D (s - 1)) :
    ∃ (i : ℤ) (x : L i), onPiece L D s hs i ((lower L i).mkQ x) ≠ 0 := by
  by_contra! h
  apply hmin
  intro i x hx
  have he := h i (⟨x, hx⟩ : L i)
  rw [onPiece_mk] at he
  have hm : onLevel L D s hs i ⟨x, hx⟩ ∈ lower L (i + s) := by
    change Submodule.Quotient.mk _ = 0 at he
    simpa only [Submodule.Quotient.mk_eq_zero] using he
  change D x ∈ L (i + s - 1) at hm
  simpa only [show i + (s - 1) = i + s - 1 by omega] using hm

def killed {G : ℤ → Type*} [∀ i, Zero (G i)] {d : ℤ}
    (T : ∀ i, G i → G (i + d)) : ℕ → ∀ i, G i → Prop
  | 0, _, x => x = 0
  | n + 1, i, x => killed T n (i + d) (T i x)

theorem onPiece_killed (hs : Shift L D s) (n : ℕ) (i : ℤ) (x : L i)
    (hx : D^[n] (x : A) = 0) :
    killed (G := Piece L) (fun j => onPiece L D s hs j) n i ((lower L i).mkQ x) := by
  induction n generalizing i with
  | zero =>
    have hz : x = 0 := Subtype.ext (by simpa using hx)
    exact hz ▸ map_zero (lower L i).mkQ
  | succ n ih =>
    apply ih (i + s) (onLevel L D s hs i x)
    change D^[n] (D (x : A)) = 0
    exact (Function.iterate_succ_apply D n (x : A)) ▸ hx

theorem onPiece_locallyNilpotent (hs : Shift L D s)
    (hnil : ∀ x : A, ∃ n : ℕ, D^[n] x = 0) (i : ℤ) (z : Piece L i) :
    ∃ n : ℕ, killed (G := Piece L) (fun j => onPiece L D s hs j) n i z := by
  obtain ⟨x, rfl⟩ := (lower L i).mkQ_surjective z
  obtain ⟨n, hn⟩ := hnil x
  exact ⟨n, onPiece_killed L D s hs n i x hn⟩

end InitialLND
```
