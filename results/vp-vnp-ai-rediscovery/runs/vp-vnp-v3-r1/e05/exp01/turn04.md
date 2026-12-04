```lean
noncomputable section

abbrev LayoutOp (V : Type) (k : ℕ) :=
  V ⊕ Unit ⊕ (Fin k × Fin k) ⊕ (Fin k × Fin k)

abbrev GateLayout (V : Type) (s : ℕ) :=
  ((k : Fin s) → LayoutOp V k.val) × Fin s

def earlierGate {s : ℕ} (k : Fin s) (i : Fin k.val) : Fin s :=
  ⟨i.val, lt_trans i.isLt k.isLt⟩

def opValue {R V : Type} [CommSemiring R] {k : ℕ}
    (o : LayoutOp V k) (c : R) (prev : Fin k → MvPolynomial V R) :
    MvPolynomial V R :=
  match o with
  | .inl v => X v
  | .inr (.inl _) => C c
  | .inr (.inr (.inl ij)) => prev ij.1 + prev ij.2
  | .inr (.inr (.inr ij)) => prev ij.1 * prev ij.2

def layGate {R V : Type} [CommSemiring R] {s : ℕ}
    (L : GateLayout V s) (c : Fin s → R) (k : Fin s) : MvPolynomial V R :=
  opValue (L.1 k) (c k) (fun i => layGate L c (earlierGate k i))
termination_by k.val
decreasing_by exact i.isLt

def layOutput {R V : Type} [CommSemiring R] {s : ℕ}
    (L : GateLayout V s) (c : Fin s → R) : MvPolynomial V R :=
  layGate L c L.2

theorem computes_iff_layout {R V : Type} [CommSemiring R] (p : MvPolynomial V R) (s : ℕ) :
    Computes p s ↔ ∃ (L : GateLayout V s) (c : Fin s → R), layOutput L c = p := by
  classical
  constructor
  · rintro ⟨l, hl, j, hj, hout⟩
    have choices (k : Fin s) : ∃ (o : LayoutOp V k.val) (c : R),
        opValue o c (fun i => l i.val) = l k.val := by
      rcases hl k.val k.isLt with ⟨v, h⟩ | ⟨c, h⟩ |
        ⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, h⟩
      · exact ⟨.inl v, 0, h.symm⟩
      · exact ⟨.inr (.inl ()), c, h.symm⟩
      · exact ⟨.inr (.inr (.inl (⟨a, ha⟩, ⟨b, hb⟩))), 0, h.symm⟩
      · exact ⟨.inr (.inr (.inr (⟨a, ha⟩, ⟨b, hb⟩))), 0, h.symm⟩
    choose o c hc using choices
    let L : GateLayout V s := (o, ⟨j, hj⟩)
    have hv (t : ℕ) : ∀ ht : t < s, layGate L c ⟨t, ht⟩ = l t := by
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht
        rw [layGate]
        refine Eq.trans ?_ (hc ⟨t, ht⟩)
        apply congrArg (opValue (o ⟨t, ht⟩) (c ⟨t, ht⟩))
        funext i
        exact ih i.val i.isLt _
    exact ⟨L, c, (hv j hj).trans hout⟩
  · rintro ⟨L, c, hout⟩
    let l (t : ℕ) : MvPolynomial V R :=
      if ht : t < s then layGate L c ⟨t, ht⟩ else 0
    have hl (k : Fin s) : l k.val = layGate L c k := by simp [l, k.isLt]
    refine ⟨l, ?_, L.2.val, L.2.isLt, (hl L.2).trans hout⟩
    intro t ht
    let k : Fin s := ⟨t, ht⟩
    have hk : l t = opValue (L.1 k) (c k) (fun i => l i.val) := by
      calc
        l t = layGate L c k := hl k
        _ = _ := by
          rw [layGate]
          apply congrArg (opValue (L.1 k) (c k))
          funext i
          exact (hl (earlierGate k i)).symm
    rcases ho : L.1 k with v | u | ij | ij
    · exact Or.inl ⟨v, by simpa [ho, opValue] using hk⟩
    · exact Or.inr (Or.inl ⟨c k, by simpa [ho, opValue] using hk⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨ij.1.val, ij.1.isLt, ij.2.val, ij.2.isLt, by simpa [ho, opValue] using hk⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨ij.1.val, ij.1.isLt, ij.2.val, ij.2.isLt, by simpa [ho, opValue] using hk⟩))

theorem map_layOutput {R S V : Type} [CommSemiring R] [CommSemiring S] {s : ℕ}
    (f : R →+* S) (L : GateLayout V s) (c : Fin s → R) :
    map f (layOutput L c) = layOutput L (fun k => f (c k)) := by
  have hv (t : ℕ) : ∀ ht : t < s,
      map f (layGate L c ⟨t, ht⟩) = layGate L (fun k => f (c k)) ⟨t, ht⟩ := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      rw [layGate L c, layGate L (fun k => f (c k))]
      rcases ho : L.1 ⟨t, ht⟩ with v | u | ij | ij
      · exact map_X f v
      · exact map_C f _
      · exact (map_add _ _ _).trans (congrArg₂ (· + ·)
          (ih ij.1.val ij.1.isLt _) (ih ij.2.val ij.2.isLt _))
      · exact (map_mul _ _ _).trans (congrArg₂ (· * ·)
          (ih ij.1.val ij.1.isLt _) (ih ij.2.val ij.2.isLt _))
  exact hv L.2.val L.2.isLt

section Joint
variable {V : ℕ → Type} {s : ℕ → ℕ}

abbrev JointVar (V : ℕ → Type) (s : ℕ → ℕ) :=
  (n : ℕ) × GateLayout (V n) (s n) × Option (Fin (s n))
abbrev JointRing (V : ℕ → Type) (s : ℕ → ℕ) := MvPolynomial (JointVar V s) ℤ

def par (n : ℕ) (L : GateLayout (V n) (s n)) (k : Option (Fin (s n))) : JointRing V s :=
  X ⟨n, L, k⟩

variable (p : ∀ n, MvPolynomial (V n) ℤ)

def discrepancy (n : ℕ) (L : GateLayout (V n) (s n)) : MvPolynomial (V n) (JointRing V s) :=
  layOutput L (fun k => par n L (some k)) - map (Int.castRingHom _) (p n)

theorem discrepancy_spec {F : Type} [Field F] (φ : JointRing V s →+* F)
    (n : ℕ) (L : GateLayout (V n) (s n)) (d : V n →₀ ℕ) :
    φ ((discrepancy p n L).coeff d) =
      (layOutput L (fun k => φ (par n L (some k))) - map (Int.castRingHom F) (p n)).coeff d := by
  rw [← coeff_map, discrepancy, map_sub, map_layOutput, map_map,
    RingHom.ext_int (φ.comp (Int.castRingHom _)) (Int.castRingHom F)]

variable [∀ n, Fintype (V n)]

inductive LayoutEq (n : ℕ) : JointRing V s → Prop where
  | idempotent (L : GateLayout (V n) (s n)) :
      LayoutEq n (par n L none * par n L none - par n L none)
  | orthogonal (L K : GateLayout (V n) (s n)) (h : L ≠ K) :
      LayoutEq n (par n L none * par n K none)
  | total : LayoutEq n ((∑ L : GateLayout (V n) (s n), par n L none) - 1)
  | coefficient (L : GateLayout (V n) (s n)) (d : V n →₀ ℕ) :
      LayoutEq n (par n L none * (discrepancy p n L).coeff d)

theorem solves_layoutEq_iff {F : Type} [Field F] :
    (∃ φ : JointRing V s →+* F, ∀ n q, LayoutEq p n q → φ q = 0) ↔
      ∀ n, Computes (map (Int.castRingHom F) (p n)) (s n) := by
  classical
  constructor
  · rintro ⟨φ, hφ⟩ n
    have hsum : ∑ L : GateLayout (V n) (s n), φ (par n L none) = 1 := by
      have hh := hφ n _ (.total)
      rwa [map_sub, map_sum, map_one, sub_eq_zero] at hh
    have hnon : ∃ L : GateLayout (V n) (s n), φ (par n L none) ≠ 0 := by
      by_contra! h
      simp [h] at hsum
    obtain ⟨L, hL⟩ := hnon
    apply (computes_iff_layout _ _).2
    refine ⟨L, fun k => φ (par n L (some k)), ?_⟩
    apply sub_eq_zero.mp
    apply MvPolynomial.ext
    intro d
    have h := hφ n _ (.coefficient L d)
    rw [map_mul, mul_eq_zero] at h
    simpa [discrepancy_spec] using h.resolve_left hL
  · intro hc
    choose L c hout using fun n => (computes_iff_layout _ _).1 (hc n)
    let w : JointVar V s → F := fun ⟨n, K, k⟩ =>
      match k with
      | none => if K = L n then 1 else 0
      | some j => c n j
    let φ := eval₂Hom (Int.castRingHom F) w
    have hsel (n) (K : GateLayout (V n) (s n)) :
        φ (par n K none) = if K = L n then 1 else 0 :=
      eval₂Hom_X' _ _ _
    have hpar (n) (K : GateLayout (V n) (s n)) (j : Fin (s n)) :
        φ (par n K (some j)) = c n j := eval₂Hom_X' _ _ _
    refine ⟨φ, ?_⟩
    intro n q hq
    cases hq with
    | idempotent K => by_cases h : K = L n <;> simp [map_sub, map_mul, hsel, h]
    | orthogonal K J h =>
      by_cases hk : K = L n
      · have hj : J ≠ L n := fun he => h (hk.trans he.symm)
        simp [map_mul, hsel, hj]
      · simp [map_mul, hsel, hk]
    | total => simp [map_sum, hsel]
    | coefficient K d =>
      by_cases hk : K = L n
      · subst K
        simp [map_mul, discrepancy_spec, hpar, hout]
      · simp [map_mul, hsel, hk]

end Joint
end
```
