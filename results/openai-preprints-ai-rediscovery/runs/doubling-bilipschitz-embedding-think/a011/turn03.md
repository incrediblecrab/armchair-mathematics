```lean
namespace CopyTracks

theorem multiscale_copy_transport_budget {X E : Type*} [Fintype X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : X → E) (n : ℕ) (T mate : ℕ → Equiv.Perm X) (A : ℕ → Finset X)
    (hT : ∀ h < n, ∀ x, T (h+1) x = T h (T h x))
    (hmid : ∀ h < n, ∀ x ∈ A h, F (T h x) = F (T h (mate h x))) :
    (∑ h ∈ Finset.range n, (1/4 : ℝ)^(h+1) *
      ∑ x ∈ A h, dist (F (T (h+1) x) - F (T (h+1) (mate h x)))
        (F (mate h x) - F x)^2) ≤
      4 * ∑ x : X, dist (F x) (F (T 0 x))^2 := by
  classical
  have reindex (s : Equiv.Perm X) (g : X → ℝ) :
      (∑ x : X, g (s x)) = ∑ x : X, g x := by
    first
    | exact Equiv.sum_comp s g
    | exact Fintype.sum_equiv s (fun x => g (s x)) g (fun _ => rfl)
    | apply Finset.sum_bij (fun x _ => s x)
      · intros
        exact Finset.mem_univ _
      · intro x _ y _ h
        exact s.injective h
      · intro y _
        exact ⟨s.symm y, Finset.mem_univ _, s.apply_symm_apply y⟩
      · intros
        rfl
  let B (h : ℕ) (x : X) : E :=
    (F x - F (T h x)) + (F (T (h+1) x) - F (T h x))
  let e (h : ℕ) (x : X) : ℝ := dist (F x) (F (T h x))^2
  let V (h : ℕ) : ℝ := ∑ x : X, e h x
  let M (h : ℕ) : ℝ := ∑ x : X, ‖B h x‖^2
  have term (h : ℕ) (hh : h < n) (x : X) :
      ‖B h x‖^2 = 2 * e h x + 2 * e h (T h x) - e (h+1) x := by
    let u := F x - F (T h x)
    let v := F (T (h+1) x) - F (T h x)
    have h₀ : e h x = ‖u‖^2 := by simp only [e, u, dist_eq_norm]
    have h₁ : e h (T h x) = ‖v‖^2 := by
      dsimp only [e, v]
      rw [← hT h hh x, dist_comm, dist_eq_norm]
    have h₂ : e (h+1) x = ‖u-v‖^2 := by
      have eq : F x - F (T (h+1) x) = u-v := by
        dsimp only [u, v]
        abel
      simp only [e, dist_eq_norm, eq]
    rw [h₀, h₁, h₂]
    change ‖u+v‖^2 = 2 * ‖u‖^2 + 2 * ‖v‖^2 - ‖u-v‖^2
    rw [norm_add_sq_real u v, norm_sub_sq_real u v]
    ring
  have exactLevel (h : ℕ) (hh : h < n) : M h = 4 * V h - V (h+1) := by
    have perm := reindex (T h) (e h)
    simp only [M, V, term h hh, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, perm]
    ring
  have telescope (m : ℕ) (hm : m ≤ n) :
      (∑ h ∈ Finset.range m, (1/4 : ℝ)^(h+1) * M h) +
        (1/4 : ℝ)^m * V m = V 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hh : m < n := by omega
      have old := ih hh.le
      rw [Finset.sum_range_succ, exactLevel m hh, pow_succ (1/4 : ℝ) m]
      linear_combination old
  have energy : (∑ h ∈ Finset.range n, (1/4 : ℝ)^(h+1) * M h) ≤ V 0 := by
    have hv : 0 ≤ V n := Finset.sum_nonneg fun x _ => sq_nonneg _
    linarith only [telescope n le_rfl,
      mul_nonneg (by positivity : 0 ≤ (1/4 : ℝ)^n) hv]
  let J (h : ℕ) (x : X) : ℝ :=
    dist (F (T (h+1) x) - F (T (h+1) (mate h x))) (F (mate h x) - F x)^2
  have edge (h : ℕ) (hh : h < n) (x : X) (hx : x ∈ A h) :
      J h x ≤ 2 * (‖B h x‖^2 + ‖B h (mate h x)‖^2) := by
    have eq : (F (T (h+1) x) - F (T (h+1) (mate h x))) -
        (F (mate h x) - F x) = B h x - B h (mate h x) := by
      dsimp only [B]
      rw [hmid h hh x hx]
      abel
    dsimp only [J]
    rw [dist_eq_norm, eq]
    have t := pow_le_pow_left₀ (norm_nonneg (B h x - B h (mate h x)))
      (norm_sub_le (B h x) (B h (mate h x))) 2
    nlinarith only [t, sq_nonneg (‖B h x‖ - ‖B h (mate h x)‖)]
  have level (h : ℕ) (hh : h < n) : (∑ x ∈ A h, J h x) ≤ 4 * M h := calc
    _ ≤ ∑ x ∈ A h, 2 * (‖B h x‖^2 + ‖B h (mate h x)‖^2) :=
      Finset.sum_le_sum fun x hx => edge h hh x hx
    _ ≤ ∑ x : X, 2 * (‖B h x‖^2 + ‖B h (mate h x)‖^2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ = 4 * M h := by
      have perm : (∑ x : X, ‖B h (mate h x)‖^2) = M h :=
        reindex (mate h) (fun x => ‖B h x‖^2)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, perm]
      unfold M
      ring
  change (∑ h ∈ Finset.range n, (1/4 : ℝ)^(h+1) * ∑ x ∈ A h, J h x) ≤ 4 * V 0
  calc
    _ ≤ ∑ h ∈ Finset.range n, (1/4 : ℝ)^(h+1) * (4 * M h) :=
      Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left
        (level h (Finset.mem_range.mp hh)) (by positivity)
    _ = 4 * ∑ h ∈ Finset.range n, (1/4 : ℝ)^(h+1) * M h := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      ring
    _ ≤ _ := by linarith only [energy]

end CopyTracks
```
