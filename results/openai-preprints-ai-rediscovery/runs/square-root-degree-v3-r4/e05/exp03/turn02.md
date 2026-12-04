```lean
namespace OrbitReduction
open Classical
noncomputable section

private def splitCube (I J : Type*) : Cube (I ⊕ J) ≃ Cube I × Cube J where
  toFun x := (x ∘ Sum.inl, x ∘ Sum.inr)
  invFun p := Sum.elim p.1 p.2
  left_inv x := by funext i; cases i <;> rfl
  right_inv p := by cases p; rfl

private theorem avg_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : β → ℝ) :
    average (fun x => g (e x)) = average g := by
  unfold average
  rw [Fintype.card_congr e, e.sum_comp]

private theorem avg_pair {α β : Type*} [Fintype α] [Fintype β]
    (g : α → β → ℝ) :
    average (fun p : α × β => g p.1 p.2) = average (fun b => average (fun a => g a b)) := by
  unfold average
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  ring

private theorem avg_split {I J : Type*} [Fintype I] [Fintype J]
    (g : Cube I → Cube J → ℝ) :
    average (fun x : Cube (I ⊕ J) => g (x ∘ Sum.inl) (x ∘ Sum.inr)) =
      average (fun u => average (fun y => g y u)) :=
  (avg_equiv (splitCube I J) (fun p => g p.1 p.2)).trans (avg_pair g)

private theorem coeff_eq {I : Type*} [Fintype I] (j : Fintype (Cube I))
    (f : Cube I → ℝ) (s : Finset I) :
    fourierCoeff f s = @average _ j (fun x => f x * character s x) := by
  unfold fourierCoeff
  exact congrArg (fun k : Fintype (Cube I) => @average _ k (fun x => f x * character s x))
    (Subsingleton.elim _ _)

private def permCube {I : Type*} (e : Equiv.Perm I) : Equiv.Perm (Cube I) where
  toFun y := y ∘ e
  invFun y := y ∘ e.symm
  left_inv y := by funext i; simp [Function.comp]
  right_inv y := by funext i; simp [Function.comp]

private theorem char_map {I : Type*} (e : Equiv.Perm I) (s : Finset I) (x : Cube I) :
    character (s.map e.toEmbedding) x = character s (x ∘ e) := by
  simp [character, Function.comp]

private theorem coeff_perm {I : Type*} [Fintype I] (e : Equiv.Perm I)
    (f : Cube I → ℝ) (s : Finset I) :
    fourierCoeff (fun x => f (x ∘ e)) s =
      fourierCoeff f (s.map e.symm.toEmbedding) := by
  rw [coeff_eq (inferInstance : Fintype (Cube I)), coeff_eq (inferInstance : Fintype (Cube I))]
  let h := fun y : Cube I => f y * character (s.map e.symm.toEmbedding) y
  calc
    _ = average (fun x => h (permCube e x)) := by
          congr 1
          funext x
          dsimp only [h]
          rw [char_map]
          simp [permCube, Function.comp_def]
    _ = _ := avg_equiv (permCube e) h

def route {I J : Type*} (f : Cube I → ℝ) (p : Cube J → Equiv.Perm I)
    (x : Cube (I ⊕ J)) : ℝ := f ((x ∘ Sum.inl) ∘ p (x ∘ Sum.inr))

theorem route_coeff {I J : Type*} [Fintype I] [Fintype J] (f : Cube I → ℝ)
    (p : Cube J → Equiv.Perm I) (s : Finset I) (t : Finset J) :
    fourierCoeff (route f p) (s.disjSum t) =
      average (fun u => fourierCoeff f (s.map (p u).symm.toEmbedding) * character t u) := by
  let g := fun (y : Cube I) (u : Cube J) => (f (y ∘ p u) * character s y) * character t u
  calc
    _ = average (fun x : Cube (I ⊕ J) => g (x ∘ Sum.inl) (x ∘ Sum.inr)) := by
      rw [coeff_eq (inferInstance : Fintype (Cube (I ⊕ J)))]
      congr 1
      funext x
      simp only [g, route, character, Finset.prod_disjSum, Function.comp_apply, mul_assoc]
    _ = _ := (avg_split g).trans (by
      congr 1
      funext u
      rw [← coeff_perm (p u) f s, coeff_eq (inferInstance : Fintype (Cube I))]
      simp only [g, average, ← Finset.sum_mul, mul_assoc])

private theorem coeff_zero {I : Type*} [Fintype I] (f : Cube I → ℝ) (s : Finset I)
    (h : fourierDegree f < s.card) : fourierCoeff f s = 0 := by
  by_contra hn
  exact (not_le_of_gt h) (Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))

theorem route_degree {I J : Type*} [Fintype I] [Fintype J] (f : Cube I → ℝ)
    (p : Cube J → Equiv.Perm I) :
    fourierDegree (route f p) ≤ fourierDegree f + Fintype.card J := by
  apply Finset.sup_le
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  by_contra! h
  have hcard := Finset.card_disjSum s.toLeft s.toRight
  rw [Finset.toLeft_disjSum_toRight] at hcard
  have hb := Finset.card_le_univ s.toRight
  have hl : fourierDegree f < s.toLeft.card := by omega
  apply hn
  rw [← Finset.toLeft_disjSum_toRight (u := s), route_coeff]
  have hz (u : Cube J) : fourierCoeff f (s.toLeft.map (p u).symm.toEmbedding) = 0 :=
    coeff_zero _ _ (by simpa using hl)
  simp [hz, average]

def shift {M : Type*} (v : Cube M) : Equiv.Perm (Cube M) where
  toFun i a := Bool.xor (i a) (v a)
  invFun i a := Bool.xor (i a) (v a)
  left_inv i := by funext a; dsimp; cases i a <;> cases v a <;> rfl
  right_inv i := by funext a; dsimp; cases i a <;> cases v a <;> rfl

def delta {M : Type*} (u : Cube (Option M)) : Cube M :=
  fun a => Bool.xor (u (some a)) (u none)

def gadget {M : Type*} (f : Cube (Cube M) → ℝ) :=
  route f (fun u => shift (delta u))

private def addrEquiv {M : Type*} (i : Cube M) : Cube (Option M) ≃ Cube M × Bool where
  toFun u := ((shift (delta u)).symm i, u none)
  invFun z := fun a => match a with
    | none => z.2
    | some b => Bool.xor (Bool.xor (i b) (z.1 b)) z.2
  left_inv u := by
    funext a
    cases a with
    | none => rfl
    | some b =>
      change Bool.xor (Bool.xor (i b) (Bool.xor (i b) (Bool.xor (u (some b)) (u none)))) (u none) = _
      cases i b <;> cases u (some b) <;> cases u none <;> rfl
  right_inv z := by
    apply Prod.ext _ rfl
    funext b
    change Bool.xor (i b) (Bool.xor (Bool.xor (Bool.xor (i b) (z.1 b)) z.2) z.2) = z.1 b
    cases i b <;> cases z.1 b <;> cases z.2 <;> rfl

theorem gadget_data {M : Type*} [Fintype M] (f : Cube (Cube M) → ℝ) (i : Cube M) :
    fourierCoeff (gadget f) {Sum.inl i} =
      (Fintype.card (Cube M) : ℝ)⁻¹ * singletonSum f := by
  let g := fun j : Cube M => fourierCoeff f {j}
  have ha := avg_equiv (addrEquiv i) (fun z => g z.1)
  have hp := avg_pair (β := Bool) (fun j (_ : Bool) => g j)
  have hr := route_coeff f (fun u => shift (delta u)) {i} (∅ : Finset (Option M))
  simpa [gadget, character, g, addrEquiv, average, singletonSum] using hr.trans
    ((by simpa [character, addrEquiv, g] using ha).trans hp)

theorem gadget_degree {M : Type*} [Fintype M] (f : Cube (Cube M) → ℝ) :
    fourierDegree (gadget f) ≤ fourierDegree f + Fintype.card M + 1 := by
  simpa [gadget, Nat.add_assoc] using route_degree f (fun u => shift (delta u))

end
end OrbitReduction
```
