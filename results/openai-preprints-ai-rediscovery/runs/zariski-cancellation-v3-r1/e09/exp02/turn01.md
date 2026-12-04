```lean
namespace FivefoldParam

@[ext] structure Params (R : Type*) where
  a : R
  b : R
  u : R
  v : R
  w : R

@[ext] structure Candidate (R : Type*) [CommRing R] where
  a : R
  b : R
  t : R
  p : R
  q : R
  U : R
  V : R
  W : R
  hQ : a*q - b*p = (1+t)*t
  hT : a^2*V - b*U = t^2
  hU : (1+t)^2*U - a^2*W = p*(a*q + (1+t)*t)
  hV : (1+t)^2*V - b*W = q^2

variable {R : Type*} [CommRing R]

def forward (s : Params R) : Candidate R :=
  let t := s.a*s.v - s.b*s.u
  let V := s.v^2 + s.b*s.w
  let U := s.a^2*s.w + 2*s.a*s.v*s.u - s.b*s.u^2
  let W := s.w - (2*s.u + U)*V
  { a := s.a, b := s.b, t := t, p := s.u + U, q := s.v + s.a*V,
    U := U, V := V, W := W
    hQ := by dsimp only [t, U, V]; ring
    hT := by dsimp only [t, U, V]; ring
    hU := by dsimp only [t, U, V, W]; ring
    hV := by dsimp only [t, U, V, W]; ring }

def backward (x : Candidate R) : Params R :=
  { a := x.a, b := x.b, u := x.p - x.U, v := x.q - x.a*x.V,
    w := x.W + (2*(x.p - x.U) + x.U)*x.V }

theorem backward_forward (s : Params R) : backward (forward s) = s := by
  apply Params.ext <;> dsimp only [forward, backward] <;> ring

theorem reconstruct (x : Candidate R) :
    let s := backward x
    x.t = s.a*s.v - s.b*s.u ∧
    x.U = s.a^2*s.w + 2*s.a*s.v*s.u - s.b*s.u^2 ∧
    x.V = s.v^2 + s.b*s.w := by
  dsimp only [backward]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination x.hT - x.hQ
  · linear_combination x.hU + (2*x.U - x.p)*x.hQ - x.U*x.hT
  · linear_combination x.hV + 2*x.V*x.hQ - x.V*x.hT

theorem forward_backward (x : Candidate R) : forward (backward x) = x := by
  let s := backward x
  obtain ⟨ht, hU, hV⟩ := reconstruct x
  change x.t = s.a*s.v - s.b*s.u at ht
  change x.U = s.a^2*s.w + 2*s.a*s.v*s.u - s.b*s.u^2 at hU
  change x.V = s.v^2 + s.b*s.w at hV
  change forward s = x
  apply Candidate.ext
  · rfl
  · rfl
  · exact ht.symm
  · change s.u + (s.a^2*s.w + 2*s.a*s.v*s.u - s.b*s.u^2) = x.p
    rw [← hU]
    dsimp only [s, backward]
    ring
  · change s.v + s.a*(s.v^2 + s.b*s.w) = x.q
    rw [← hV]
    dsimp only [s, backward]
    ring
  · exact hU.symm
  · exact hV.symm
  · change s.w - (2*s.u + (s.a^2*s.w + 2*s.a*s.v*s.u - s.b*s.u^2))*
        (s.v^2 + s.b*s.w) = x.W
    rw [← hU, ← hV]
    dsimp only [s, backward]
    ring

def polynomialParametrization : Params R ≃ Candidate R where
  toFun := forward
  invFun := backward
  left_inv := backward_forward
  right_inv := forward_backward

end FivefoldParam
```
