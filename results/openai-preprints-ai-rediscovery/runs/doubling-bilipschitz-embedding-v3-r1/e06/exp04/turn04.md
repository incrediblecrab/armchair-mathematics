```lean
namespace BagDP

abbrev DMat (V : Type*) := V → V → ℝ

def sqd {V E : Type*} [PseudoMetricSpace E] (p : V → E) : DMat V :=
  fun i j => dist (p i) (p j) ^ 2

def Match {V : Type*} (s : Finset V) (M N : DMat V) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, M i j = N i j

inductive Tree (V : Type*) where
  | tip (s : Finset V) (test : (s → s → ℝ) → Prop)
  | graft (parent child : Tree V)

namespace Tree

variable {V : Type*} [DecidableEq V]

def bag : Tree V → Finset V
  | .tip s _ => s
  | .graft l _ => bag l

def verts : Tree V → Finset V
  | .tip s _ => s
  | .graft l r => verts l ∪ verts r

theorem bag_sub (t : Tree V) : t.bag ⊆ t.verts := by
  induction t with
  | tip => exact Finset.Subset.rfl
  | graft l r hl _ => exact fun _ hi => Finset.mem_union_left _ (hl hi)

def valid : Tree V → Prop
  | .tip _ _ => True
  | .graft l r => valid l ∧ valid r ∧ verts l ∩ verts r ⊆ bag l ∩ bag r

def accepts (M : DMat V) : Tree V → Prop
  | .tip s test => test (fun i j : s => M i j)
  | .graft l r => accepts M l ∧ accepts M r

theorem transfer (t : Tree V) {M N : DMat V} (h : Match t.verts M N)
    (ht : t.accepts M) : t.accepts N := by
  induction t with
  | tip s test =>
    have e : (fun i j : s => M i j) = (fun i j : s => N i j) :=
      funext fun i => funext fun j => h i i.property j j.property
    change test (fun i j : s => N i j)
    rw [← e]
    exact ht
  | graft l r hl hr =>
    exact ⟨hl (fun i hi j hj =>
      h i (Finset.mem_union_left _ hi) j (Finset.mem_union_left _ hj)) ht.1,
      hr (fun i hi j hj =>
      h i (Finset.mem_union_right _ hi) j (Finset.mem_union_right _ hj)) ht.2⟩

def solve (localTest : Finset V → DMat V → Prop) : Tree V → DMat V → Prop
  | .tip s test, M => localTest s M ∧ test (fun i j : s => M i j)
  | .graft l r, M =>
      solve localTest l M ∧
        ∃ N : DMat V, Match (bag l ∩ bag r) N M ∧ solve localTest r N

theorem solve_iff {E : Type*} [PseudoMetricSpace E]
    (localTest : Finset V → DMat V → Prop)
    (hlocal : ∀ s M, localTest s M ↔ ∃ p : V → E, Match s (sqd p) M)
    (patch : ∀ (s t : Finset V) (p q : V → E),
      Match (s ∩ t) (sqd q) (sqd p) →
      ∃ u : V → E, (∀ i ∈ s, u i = p i) ∧
        ∀ i ∈ t, ∀ j ∈ t, dist (u i) (u j) = dist (q i) (q j))
    (t : Tree V) (hv : t.valid) (M : DMat V) :
    t.solve localTest M ↔ ∃ p : V → E, t.accepts (sqd p) ∧ Match t.bag (sqd p) M := by
  induction t generalizing M with
  | tip s test =>
    constructor
    · rintro ⟨hl, hm⟩
      obtain ⟨p, hp⟩ := (hlocal s M).mp hl
      exact ⟨p, (tip s test).transfer (fun i hi j hj => (hp i hi j hj).symm) hm, hp⟩
    · rintro ⟨p, hp, hm⟩
      exact ⟨(hlocal s M).mpr ⟨p, hm⟩, (tip s test).transfer hm hp⟩
  | graft l r il ir =>
    obtain ⟨vl, vr, sep⟩ := hv
    constructor
    · rintro ⟨sl, N, boundary, sr⟩
      obtain ⟨p, ap, mp⟩ := (il vl M).mp sl
      obtain ⟨q, aq, mq⟩ := (ir vr N).mp sr
      have agree : Match (l.verts ∩ r.verts) (sqd q) (sqd p) := by
        intro i hi j hj
        have hi' := Finset.mem_inter.mp (sep hi)
        have hj' := Finset.mem_inter.mp (sep hj)
        exact (mq i hi'.2 j hj'.2).trans
          ((boundary i (sep hi) j (sep hj)).trans (mp i hi'.1 j hj'.1).symm)
      obtain ⟨u, up, uq⟩ := patch _ _ p q agree
      have left : Match l.verts (sqd p) (sqd u) := by
        intro i hi j hj
        simp only [sqd, up i hi, up j hj]
      have right : Match r.verts (sqd q) (sqd u) := by
        intro i hi j hj
        exact congrArg (fun z : ℝ => z ^ 2) (uq i hi j hj).symm
      refine ⟨u, ⟨l.transfer left ap, r.transfer right aq⟩, ?_⟩
      intro i hi j hj
      exact (left i (l.bag_sub hi) j (l.bag_sub hj)).symm.trans (mp i hi j hj)
    · rintro ⟨p, ap, mp⟩
      refine ⟨(il vl M).mpr ⟨p, ap.1, mp⟩, sqd p, ?_,
        (ir vr (sqd p)).mpr ⟨p, ap.2, fun _ _ _ _ => rfl⟩⟩
      intro i hi j hj
      exact mp i (Finset.mem_inter.mp hi).1 j (Finset.mem_inter.mp hj).1

end Tree
end BagDP
```
