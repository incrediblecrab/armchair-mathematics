```lean
namespace UniversalVerifier

structure Weights (I A : Type) where
  bias : ℕ → A
  input : ℕ → I → A
  lin : ℕ → ℕ → A
  quad : ℕ → ℕ → ℕ → A

def Weights.transport {I A B : Type} (w : Weights I A) (φ : A → B) : Weights I B where
  bias t := φ (w.bias t)
  input t v := φ (w.input t v)
  lin t i := φ (w.lin t i)
  quad t i j := φ (w.quad t i j)

def newLayer {I A : Type} [Fintype I] [CommSemiring A]
    (w : Weights I A) (x : I → A) (t : ℕ) (H : ℕ → ℕ → A) (k : ℕ) : A :=
  (if k = 0 then ∑ v, w.input t v * x v else 0) +
    (∑ i ∈ Finset.range t, w.lin t i * H i k) +
    ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range t,
      w.quad t i j * ∑ a ∈ Finset.range k, H i a * H j (k - 1 - a)

def history {I A : Type} [Fintype I] [CommSemiring A]
    (w : Weights I A) (x : I → A) : ℕ → ℕ → ℕ → A
  | 0 => fun _ _ => 0
  | t + 1 => fun i k =>
      if i = t then newLayer w x t (history w x t) k else history w x t i k

def readout {I A : Type} [Fintype I] [CommSemiring A] (s d : ℕ)
    (w : Weights I A) (x : I → A) (sel : Fin s → A) : A :=
  ∑ t : Fin s, sel t * (w.bias t + ∑ k ∈ Finset.range d, history w x s t k)

theorem history_map {I A B : Type} [Fintype I] [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (w : Weights I A) (x : I → A) (t i k : ℕ) :
    φ (history w x t i k) =
      history (w.transport φ) (fun v => φ (x v)) t i k := by
  induction t generalizing i k with
  | zero => simp [history]
  | succ t ih =>
    by_cases hi : i = t
    · subst i
      by_cases hk : k = 0 <;>
        simp [history, newLayer, Weights.transport, hk, map_sum, ih]
    · simp [history, hi, ih]

inductive Atom (s : ℕ) (I : Type) where
  | bias (t : Fin (s + 1))
  | input (t : Fin (s + 1)) (v : I)
  | lin (t i : Fin (s + 1))
  | quad (t i j : Fin (s + 1))
  | select (o : Fin s)
  deriving Fintype

def slot (s t : ℕ) : Fin (s + 1) :=
  ⟨min t s, Nat.lt_succ_of_le (min_le_right _ _)⟩

def atomWeights {I A : Type} (s : ℕ) (a : Atom s I → A) : Weights I A where
  bias t := a (.bias (slot s t))
  input t v := a (.input (slot s t) v)
  lin t i := a (.lin (slot s t) (slot s i))
  quad t i j := a (.quad (slot s t) (slot s i) (slot s j))

def core {I A : Type} [Fintype I] [CommSemiring A] (s d : ℕ)
    (a : Atom s I → A) (x : I → A) : A :=
  readout s d (atomWeights s a) x (fun t => a (.select t))

theorem core_map {I A B : Type} [Fintype I] [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (s d : ℕ) (a : Atom s I → A) (x : I → A) :
    φ (core s d a x) = core s d (fun z => φ (a z)) (fun v => φ (x v)) := by
  simp only [core, readout, map_sum, map_mul, map_add, history_map]
  rfl

noncomputable def genericPoly (I R : Type) [Fintype I] [CommSemiring R] (s d : ℕ) :
    MvPolynomial (Atom s I ⊕ I) R :=
  core s d (fun a => X (.inl a)) (fun v => X (.inr v))

abbrev Slots (m : ℕ) := Fin m ⊕ Fin m
abbrev Public (A : Type) (m : ℕ) := A ⊕ (Fin m ⊕ Fin m)
abbrev Params (m : ℕ) := Atom m (Slots m)

def wire {A : Type} {m : ℕ} : A ⊕ Slots m → Public A m ⊕ Fin m
  | .inl a => .inl (.inl a)
  | .inr (.inl v) => .inl (.inr (.inl v))
  | .inr (.inr j) => .inr j

noncomputable def masked {A F : Type} [CommRing F] {m : ℕ}
    (q : MvPolynomial (A ⊕ Slots m) F) : MvPolynomial (Public A m ⊕ Fin m) F :=
  (∏ j : Fin m, (1 - X (.inl (.inr (.inr j))) * X (.inr j))) * rename wire q

noncomputable def verifier (F : Type) [Field F] (m : ℕ) :
    MvPolynomial (Public (Params m) m ⊕ Fin m) F :=
  masked (genericPoly (Slots m) F m m)

noncomputable def U (F : Type) [Field F] : Family F where
  vars m := Public (Params m) m
  poly m := ∑ e : Fin m → Bool,
    aeval (Sum.elim X fun j => if e j then 1 else 0) (verifier F m)

noncomputable def plug {V J R : Type} [CommSemiring R] (e : J → Bool) :
    MvPolynomial (V ⊕ J) R →ₐ[R] MvPolynomial V R :=
  aeval (Sum.elim X fun j => if e j then 1 else 0)

noncomputable def bitSum {V J R : Type} [CommSemiring R] [Fintype J] [DecidableEq J]
    (p : MvPolynomial (V ⊕ J) R) : MvPolynomial V R :=
  ∑ e : J → Bool, plug e p

-- Unlike `U`, the same coefficient formula is defined already over the integers.
noncomputable def template (R : Type) [CommRing R] (m : ℕ) :
    MvPolynomial (Public (Params m) m) R :=
  bitSum (masked (genericPoly (Slots m) R m m))

theorem map_generic {R S I : Type} [CommSemiring R] [CommSemiring S] [Fintype I]
    (φ : R →+* S) (s d : ℕ) :
    MvPolynomial.map φ (genericPoly I R s d) = genericPoly I S s d := by
  unfold genericPoly
  rw [core_map]
  simp only [MvPolynomial.map_X]

theorem map_renamed {R S V W : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (ι : V → W) (p : MvPolynomial V R) :
    MvPolynomial.map φ (rename ι p) = rename ι (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, hp, MvPolynomial.map_X, MvPolynomial.rename_X]

theorem map_masked {R S A : Type} [CommRing R] [CommRing S] {m : ℕ}
    (φ : R →+* S) (q : MvPolynomial (A ⊕ Slots m) R) :
    MvPolynomial.map φ (masked q) = masked (MvPolynomial.map φ q) := by
  unfold masked
  simp only [map_mul, map_prod, map_sub, map_one, MvPolynomial.map_X, map_renamed]

theorem map_plug {R S V J : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (e : J → Bool) (p : MvPolynomial (V ⊕ J) R) :
    MvPolynomial.map φ (plug e p) = plug e (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [plug]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    cases v with
    | inl v => simp [plug]
    | inr j => cases h : e j <;> simp [plug, h]

theorem map_template {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (m : ℕ) :
    MvPolynomial.map φ (template R m) = template S m := by
  simp only [template, bitSum, map_sum, map_plug, map_masked, map_generic]

theorem U_from_integers (F : Type) [Field F] (m : ℕ) :
    MvPolynomial.map (Int.castRingHom F) (template ℤ m) = (U F).poly m :=
  map_template (Int.castRingHom F) m

theorem computes_map_coeff {R S V : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {p : MvPolynomial V R} {s : ℕ} (h : Computes p s) :
    Computes (MvPolynomial.map φ p) s := by
  obtain ⟨l, hl, o, ho, hout⟩ := h
  refine ⟨fun i => MvPolynomial.map φ (l i), ?_, o, ho, congrArg (MvPolynomial.map φ) hout⟩
  intro i hi
  rcases hl i hi with ⟨v, he⟩ | ⟨a, he⟩ | ⟨u, hu, z, hz, he⟩ | ⟨u, hu, z, hz, he⟩
  · exact Or.inl ⟨v, by simp [he]⟩
  · exact Or.inr (Or.inl ⟨φ a, by simp [he]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨u, hu, z, hz, by simp [he]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u, hu, z, hz, by simp [he]⟩))

theorem U_vp_ascends {F E : Type} [Field F] [Field E] (φ : F →+* E)
    (h : U F ∈ VP F) : U E ∈ VP E := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun m => ?_⟩
  obtain ⟨hv, hd, hs⟩ := ha m
  have he : MvPolynomial.map φ ((U F).poly m) = (U E).poly m := map_template φ m
  refine ⟨hv, ?_, ?_⟩
  · rw [← he]
    apply le_trans _ hd
    first | apply MvPolynomial.totalDegree_map_le | exact?
  · rw [← he]
    exact computes_map_coeff φ hs

def CoversSums {F : Type} [Field F] (u : Family F) : Prop :=
  ∀ (m r : ℕ) (V : Type) [Fintype V] (g : MvPolynomial (V ⊕ Fin r) F),
    Fintype.card V + r ≤ m → Computes g m → g.totalDegree ≤ m →
      ∃ θ : u.vars m → MvPolynomial V F,
        (∀ v, (∃ i, θ v = X i) ∨ ∃ c, θ v = C c) ∧
        aeval θ (u.poly m) = bitSum g

-- Explicit interfaces so the linkage can be checked in a single isolated block.
section Link
variable (F : Type) [Field F]
variable (realize : ∀ {I : Type} [Fintype I] {s d : ℕ} (p : MvPolynomial I F),
  Computes p s → p.totalDegree ≤ d →
    ∃ c : Atom s I → F, aeval (Sum.elim (fun a => C (c a)) X) (genericPoly I F s d) = p)
variable (project : ∀ {A V : Type} [Fintype V] {m r : ℕ}
  (q : MvPolynomial (A ⊕ Slots m) F) (g : MvPolynomial (V ⊕ Fin r) F),
  (∀ p : MvPolynomial (Slots m) F, Computes p m → p.totalDegree ≤ m →
    ∃ c : A → F, aeval (Sum.elim (fun a => C (c a)) X) q = p) →
  Fintype.card V + r ≤ m → Computes g m → g.totalDegree ≤ m →
    ∃ θ : Public A m → MvPolynomial V F,
      (∀ u, (∃ v, θ u = X v) ∨ ∃ a, θ u = C a) ∧
      aeval θ (bitSum (masked q)) = bitSum g)

theorem U_covers_link : CoversSums (U F) := by
  intro m r V inst g hv hs hd
  exact project (genericPoly (Slots m) F m m) g (fun p hp hdeg => realize p hp hdeg) hv hs hd

end Link

theorem field_collapse_ascends_of_U {F E : Type} [Field F] [Field E] (φ : F →+* E)
    (hF : U F ∈ VP F ↔ VP F = VNP F) (hE : U E ∈ VP E ↔ VP E = VNP E) :
    VP F = VNP F → VP E = VNP E :=
  fun h => hE.mp (U_vp_ascends φ (hF.mpr h))

end UniversalVerifier
```
