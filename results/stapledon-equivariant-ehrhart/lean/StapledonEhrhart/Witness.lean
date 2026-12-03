import StapledonEhrhart.Statement

/-!
# The witness: S₃ × C₅ acting on the join P of Q and R

Coordinates on M′ = ℤ^Idx, Idx = (Fin 3 ⊕ Fin 2) ⊕ (Fin 5 ⊕ Fin 5):
* the Q block L_Q = ℤ³ ⊕ ℤ ⊕ ℤ with coordinates (x, w, h), where S₃ permutes x;
* the R block L_R = {(a, b) ∈ ℤ⁵ ⊕ ℤ⁵ : Σa, Σb even} in the basis g_k = e_k + e_{k+1} of each
  even-sum lattice (a_k = c_k + c_{k−1}); there z rotates both blocks one step and odd elements
  of S₃ exchange them, so the whole action is by permutations of coordinates;
* the height is h + Σc + Σd (= h + (Σa + Σb)/2).
The vertices: the apex (0, 1, 1), (−e_i, −1, 1) and (u − e_i, −1, 1) of Q (u = (1,1,1)), and the
ten points 2f_k of R, which in the c- and d-coordinates are the cyclic shifts of
(1, −1, 1, −1, 1) (`alt k`).
-/

namespace Stapledon122

open Finset Matrix Equiv

abbrev Idx := (Fin 3 ⊕ Fin 2) ⊕ (Fin 5 ⊕ Fin 5)

def rot : Multiplicative (ZMod 5) →* Perm (Fin 5) where
  toFun z := finRotate 5 ^ (Multiplicative.toAdd z).val
  map_one' := by decide
  map_mul' := by decide

def swapR : ℤˣ →* Perm (Fin 5 ⊕ Fin 5) where
  toFun u := if u = 1 then 1 else Equiv.sumComm (Fin 5) (Fin 5)
  map_one' := by simp
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl
    · simp
    · simp
    · simp
    · ext (i | i) <;> rfl

def diagR : Perm (Fin 5) →* Perm (Fin 5 ⊕ Fin 5) :=
  (Perm.sumCongrHom _ _).comp ((MonoidHom.id _).prod (MonoidHom.id _))

theorem swapR_comm (u : ℤˣ) (s : Perm (Fin 5)) : Commute (swapR u) (diagR s) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [swapR]
  · show (if (-1 : ℤˣ) = 1 then 1 else Equiv.sumComm (Fin 5) (Fin 5)) * diagR s =
      diagR s * (if (-1 : ℤˣ) = 1 then 1 else Equiv.sumComm (Fin 5) (Fin 5))
    rw [if_neg (by decide)]
    ext (i | i) <;> rfl

def piR : G →* Perm (Fin 5 ⊕ Fin 5) :=
  MonoidHom.noncommCoprod (swapR.comp Perm.sign) (diagR.comp rot)
    (fun p z => swapR_comm _ _)

def piQ : Perm (Fin 3) →* Perm (Fin 3 ⊕ Fin 2) :=
  (Perm.sumCongrHom _ _).comp (MonoidHom.inl _ _)

def piG : G →* Perm Idx :=
  (Perm.sumCongrHom _ _).comp ((piQ.comp (MonoidHom.fst _ _)).prod piR)

def ρW : G →* Matrix Idx Idx ℤ := (Matrix.permMatrixHom (R := ℤ)).comp piG

def ℓW : Idx → ℤ := Sum.elim (Sum.elim 0 ![0, 1]) (Sum.elim 1 1)

def vtx (x : Fin 3 → ℤ) (w h : ℤ) (c d : Fin 5 → ℤ) : Idx → ℤ :=
  Sum.elim (Sum.elim x ![w, h]) (Sum.elim c d)

def alt (k : Fin 5) : Fin 5 → ℤ := fun j => if (j - k).val % 2 = 0 then 1 else -1

abbrev VIdx := Unit ⊕ (Fin 3 ⊕ Fin 3) ⊕ (Fin 5 ⊕ Fin 5)

def vert : VIdx → Idx → ℤ
  | Sum.inl _ => vtx 0 1 1 0 0
  | Sum.inr (Sum.inl (Sum.inl i)) => vtx (-Pi.single i 1) (-1) 1 0 0
  | Sum.inr (Sum.inl (Sum.inr i)) => vtx (1 - Pi.single i 1) (-1) 1 0 0
  | Sum.inr (Sum.inr (Sum.inl k)) => vtx 0 0 0 (alt k) 0
  | Sum.inr (Sum.inr (Sum.inr k)) => vtx 0 0 0 0 (alt k)

def VW : Finset (Idx → ℤ) := univ.image vert

theorem ρW_mulVec (g : G) (v : Idx → ℤ) : ρW g *ᵥ v = v ∘ ⇑(piG g)⁻¹ := by
  simp [ρW, Matrix.permMatrix_mulVec]

theorem ℓW_inv : ∀ g : G, ∀ i : Idx, ℓW (piG g i) = ℓW i := by decide +kernel

theorem height_one : ∀ k : VIdx, ℓW ⬝ᵥ vert k = 1 := by decide +kernel

theorem vert_inv : ∀ g : G, ∀ k : VIdx, ∃ k' : VIdx, vert k' = vert k ∘ ⇑(piG g)⁻¹ := by
  decide +kernel

end Stapledon122
