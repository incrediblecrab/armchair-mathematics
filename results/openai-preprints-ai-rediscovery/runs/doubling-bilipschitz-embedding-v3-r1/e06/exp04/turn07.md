```lean
namespace BagCoordinates

abbrev Rn (k : ℕ) := EuclideanSpace ℝ (Fin k)

theorem coords {k : ℕ} (x y : Rn k) :
    dist x y ^ 2 = ∑ c, (x c - y c) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp [PiLp.sub_apply, Real.norm_eq_abs]

noncomputable def join {r d : ℕ} (x : Rn r) (y : Rn d) : Rn (r+d) :=
  WithLp.toLp 2 (Fin.addCases (fun i => x i) (fun j => y j))

theorem join_sq {r d : ℕ} (x x' : Rn r) (y y' : Rn d) :
    dist (join x y) (join x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [coords, coords x x', coords y y', Fin.sum_univ_add]
  simp [join]

theorem pad {r k : ℕ} (hk : r ≤ k) : ∃ g : Rn r → Rn k, Isometry g := by
  obtain ⟨d, rfl⟩ := Nat.le.dest hk
  refine ⟨fun x => join x (0 : Rn d), Isometry.of_dist_eq (fun x y => ?_)⟩
  have H := join_sq x y (0 : Rn d) 0
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at H
  nlinarith only [H, dist_nonneg (x := join x (0 : Rn d)) (y := join y (0 : Rn d)),
    dist_nonneg (x := x) (y := y)]

theorem affine_bag_copy {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset V) (p : V → E) (o : E) (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (k : ℕ) (hk : Module.finrank ℝ W ≤ k) (hs : ∀ i ∈ s, p i - o ∈ W) :
    ∃ q : V → Rn k, ∀ i ∈ s, ∀ j ∈ s, dist (q i) (q j) = dist (p i) (p j) := by
  classical
  obtain ⟨g, hg⟩ := pad hk
  let e := (stdOrthonormalBasis ℝ W).repr
  let w (i : V) : W := if hi : i ∈ s then ⟨p i - o, hs i hi⟩ else 0
  have val (i : V) (hi : i ∈ s) : (w i : E) = p i - o := by simp [w, hi]
  refine ⟨fun i => g (e (w i)), fun i hi j hj => ?_⟩
  calc
    dist (g (e (w i))) (g (e (w j))) = dist (w i) (w j) :=
      (hg.dist_eq _ _).trans (e.isometry.dist_eq _ _)
    _ = dist (w i : E) (w j : E) := rfl
    _ = dist (p i) (p j) := by rw [val i hi, val j hj, dist_sub_right]

theorem seam_edge_certificate {V E Y : Type*} [PseudoMetricSpace E] [PseudoMetricSpace Y]
    {r d : ℕ} (edge seam : V → V → Prop)
    (p : V → E) (u : V → Rn r) (v : V → Y) (f : Y → Rn d)
    (hp : ∀ i j, edge i j ∨ seam i j → dist (p i) (p j)^2 =
      dist (u i) (u j)^2 + dist (v i) (v j)^2)
    (hv : ∀ i j, seam i j → v i = v j)
    (Q : ℝ) (hQ : 1 ≤ Q)
    (hf : ∀ i j, edge i j → dist (v i) (v j)^2 ≤ dist (f (v i)) (f (v j))^2 ∧
      dist (f (v i)) (f (v j))^2 ≤ Q * dist (v i) (v j)^2) :
    ∃ q : V → Rn (r + d),
      (∀ i j, edge i j → dist (p i) (p j)^2 ≤ dist (q i) (q j)^2 ∧
        dist (q i) (q j)^2 ≤ Q * dist (p i) (p j)^2) ∧
      ∀ i j, seam i j → dist (q i) (q j)^2 = dist (p i) (p j)^2 := by
  refine ⟨fun i => join (u i) (f (v i)), ?_, ?_⟩
  · intro i j hij
    rw [join_sq, hp i j (Or.inl hij)]
    obtain ⟨hl, hh⟩ := hf i j hij
    exact ⟨by linarith only [hl], by
      nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hQ) (sq_nonneg (dist (u i) (u j)))]⟩
  · intro i j hij
    rw [join_sq, hp i j (Or.inr hij), hv i j hij]
    simp

end BagCoordinates

namespace BagDP

abbrev DMat (V : Type*) := V → V → ℝ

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

def solve (localTest : Finset V → DMat V → Prop) : Tree V → DMat V → Prop
  | .tip s test, M => localTest s M ∧ test (fun i j : s => M i j)
  | .graft l r, M =>
      solve localTest l M ∧
        ∃ N : DMat V, Match (bag l ∩ bag r) N M ∧ solve localTest r N

def seamPair (l r : Tree V) (i j : V) : Prop :=
  i ∈ l.bag ∩ r.bag ∧ j ∈ l.bag ∩ r.bag

def certificates (localTest : Finset V → DMat V → Prop) (source : DMat V) :
    Tree V → (V → V → Prop) → Prop
  | .tip s test, keep =>
      ∃ M, localTest s M ∧ test (fun i j : s => M i j) ∧
        ∀ i j, keep i j → M i j = source i j
  | .graft l r, keep =>
      certificates localTest source l (fun i j => keep i j ∨ seamPair l r i j) ∧
      certificates localTest source r (seamPair l r)

theorem certificates_solve (localTest : Finset V → DMat V → Prop) (source : DMat V)
    (t : Tree V) (keep : V → V → Prop)
    (h : t.certificates localTest source keep) :
    ∃ M, t.solve localTest M ∧ ∀ i j, keep i j → M i j = source i j := by
  induction t generalizing keep with
  | tip s test =>
    obtain ⟨M, hM, ht, he⟩ := h
    exact ⟨M, ⟨hM, ht⟩, he⟩
  | graft l r il ir =>
    obtain ⟨M, hM, hm⟩ := il _ h.1
    obtain ⟨N, hN, hn⟩ := ir _ h.2
    refine ⟨M, ⟨hM, N, ?_, hN⟩, fun i j hij => hm i j (Or.inl hij)⟩
    intro i hi j hj
    exact (hn i j ⟨hi, hj⟩).trans (hm i j (Or.inr ⟨hi, hj⟩)).symm

end Tree
end BagDP
```
