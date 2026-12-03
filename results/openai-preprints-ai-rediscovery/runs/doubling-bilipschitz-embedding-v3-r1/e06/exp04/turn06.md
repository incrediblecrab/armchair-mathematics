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

theorem seam_compress {V E Y : Type*} [PseudoMetricSpace E] [PseudoMetricSpace Y]
    {r d : ℕ} (s B : Finset V) (hB : B ⊆ s)
    (p : V → E) (u : V → Rn r) (v : V → Y) (f : V → Rn d)
    (hp : ∀ i ∈ s, ∀ j ∈ s, dist (p i) (p j)^2 =
      dist (u i) (u j)^2 + dist (v i) (v j)^2)
    (hv : ∀ i ∈ B, ∀ j ∈ B, v i = v j)
    (Q : ℝ) (hQ : 1 ≤ Q)
    (hf : ∀ i ∈ s, ∀ j ∈ s, dist (v i) (v j)^2 ≤ dist (f i) (f j)^2 ∧
      dist (f i) (f j)^2 ≤ Q * dist (v i) (v j)^2) :
    ∃ q : V → Rn (r + d),
      (∀ i ∈ s, ∀ j ∈ s, dist (p i) (p j)^2 ≤ dist (q i) (q j)^2 ∧
        dist (q i) (q j)^2 ≤ Q * dist (p i) (p j)^2) ∧
      ∀ i ∈ B, ∀ j ∈ B, dist (q i) (q j)^2 = dist (p i) (p j)^2 := by
  refine ⟨fun i => join (u i) (f i), ?_, ?_⟩
  · intro i hi j hj
    rw [join_sq, hp i hi j hj]
    obtain ⟨hl, hh⟩ := hf i hi j hj
    exact ⟨add_le_add_left hl _, by
      nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hQ) (sq_nonneg (dist (u i) (u j)))]⟩
  · intro i hi j hj
    rw [join_sq, hp i (hB hi) j (hB hj), hv i hi j hj, dist_self]
    have hh := (hf i (hB hi) j (hB hj)).2
    rw [hv i hi j hj, dist_self] at hh
    nlinarith only [hh, sq_nonneg (dist (f i) (f j))]

end BagCoordinates
```
