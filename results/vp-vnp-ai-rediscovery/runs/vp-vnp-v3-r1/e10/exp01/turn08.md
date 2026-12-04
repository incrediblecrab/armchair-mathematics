```lean
namespace LBTri

structure Form (K B : Type) where
  input : B → K
  aux : ℕ → K

def val {K B A : Type} [Field K] [Fintype B] [CommRing A] [Algebra K A]
    (f : Form K B) (b : B → A) (z : ℕ → A) (m : ℕ) : A :=
  (∑ i, f.input i • b i) + ∑ j ∈ Finset.range m, f.aux j • z j

end LBTri

namespace LBFinite

structure Aff (K H : Type) where
  bias : K
  wt : H → K

noncomputable def realize {K H I : Type} [Field K] [Fintype H] (a : Aff K H)
    (Y : H → MvPolynomial I K) : MvPolynomial I K :=
  C a.bias + ∑ h, C (a.wt h) * Y h

def base {K I : Type} [Field K] : Option I → MvPolynomial I K
  | none => 1
  | some i => X i

def extendForm {K I : Type} [Field K] (q t : ℕ) (f : LBTri.Form K (Option I)) :
    Aff K (I ⊕ Fin q) :=
  ⟨f.input none, Sum.elim (fun i => f.input (some i))
    (fun j => if j.val < t then f.aux j.val else 0)⟩

theorem truncateSum {A : Type} [AddCommMonoid A] (f : ℕ → A) {m q : ℕ} (hm : m ≤ q) :
    (∑ j : Fin q, if j.val < m then f j.val else 0) = ∑ j ∈ Finset.range m, f j := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < m then f j else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem realize_extend {K I : Type} [Field K] [Fintype I] {q t : ℕ} (ht : t ≤ q)
    (f : LBTri.Form K (Option I)) (z : ℕ → MvPolynomial I K) :
    realize (extendForm q t f) (Sum.elim X (fun j : Fin q => z j.val)) =
      LBTri.val f base z t := by
  classical
  unfold realize LBTri.val
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp only [extendForm, Sum.elim_inl, Sum.elim_inr, base, Algebra.smul_def,
    algebraMap_eq, mul_one]
  have aux : (∑ j : Fin q, C (if j.val < t then f.aux j.val else 0) * z j.val) =
      ∑ j ∈ Finset.range t, C (f.aux j) * z j := by
    convert truncateSum (fun j => C (f.aux j) * z j) ht using 1
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all
  rw [aux]
  abel

structure Tape (K I : Type) [Field K] [Fintype I] (q : ℕ)
    (f : I → MvPolynomial I K) where
  z : Fin q → MvPolynomial I K
  L : Fin q → Aff K (I ⊕ Fin q)
  R : Fin q → Aff K (I ⊕ Fin q)
  O : I → Aff K (I ⊕ Fin q)
  earlier : ∀ t j, t ≤ j → (L t).wt (.inr j) = 0 ∧ (R t).wt (.inr j) = 0
  gate : ∀ t, z t = realize (L t) (Sum.elim X z) * realize (R t) (Sum.elim X z)
  output : ∀ i, realize (O i) (Sum.elim X z) = f i

theorem compile {K I : Type} [Field K] [Fintype I] {q : ℕ} (f : I → MvPolynomial I K)
    (z : ℕ → MvPolynomial I K) (L R : ℕ → LBTri.Form K (Option I))
    (hg : ∀ t < q, z t = LBTri.val (L t) base z t * LBTri.val (R t) base z t)
    (ho : ∀ i, ∃ o : LBTri.Form K (Option I), LBTri.val o base z q = f i) :
    Nonempty (Tape K I q f) := by
  classical
  choose o hout using ho
  refine ⟨⟨fun j => z j.val, fun t => extendForm q t.val (L t.val),
    fun t => extendForm q t.val (R t.val), fun i => extendForm q q (o i), ?_, ?_, ?_⟩⟩
  · intro t j ht
    simp [extendForm, Nat.not_lt_of_ge (show t.val ≤ j.val from ht)]
  · intro t
    simpa only [realize_extend t.isLt.le] using hg t.val t.isLt
  · intro i
    simpa only [realize_extend le_rfl] using hout i

end LBFinite
```
