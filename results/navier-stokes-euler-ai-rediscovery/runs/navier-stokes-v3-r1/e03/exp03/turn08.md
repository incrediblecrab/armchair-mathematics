```lean
open InnerProductSpace
open scoped Laplacian

namespace BalancedHead

private abbrev X := EuclideanSpace ℝ (Fin 3)
private abbrev I := Fin 3
private noncomputable abbrev e (i : I) : X := EuclideanSpace.single i 1

noncomputable def pd (i : I) (g : X → ℝ) (x : X) : ℝ := fderiv ℝ g x (e i)
noncomputable def lap (g : X → ℝ) (x : X) : ℝ := ∑ i, pd i (pd i g) x
noncomputable def adv (b : I → X → ℝ) (g : X → ℝ) (x : X) : ℝ :=
  ∑ i, b i x * pd i g x

noncomputable def head (q : X → ℝ) (b : I → X → ℝ) (x : X) :=
  q x + ∑ j, (b j x)^2 / 2

private theorem fd_sum {g : I → X → ℝ} {L : I → X →L[ℝ] ℝ} {x : X}
    (h : ∀ i, HasFDerivAt (g i) (L i) x) :
    HasFDerivAt (fun y => ∑ i, g i y) (∑ i, L i) x := by
  simp only [Fin.sum_univ_three]
  first | exact ((h 0).add (h 1)).add (h 2) | exact (h 0).add ((h 1).add (h 2))

private theorem pd_smooth {g : X → ℝ} (hg : ContDiff ℝ 2 g) (i : I) :
    ContDiff ℝ 1 (pd i g) :=
  (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp (hg.fderiv_right (by norm_num))

private theorem head_smooth {q : X → ℝ} {b : I → X → ℝ}
    (hq : ContDiff ℝ 2 q) (hb : ∀ i, ContDiff ℝ 2 (b i)) :
    ContDiff ℝ 2 (head q b) := by
  unfold head
  simp only [Fin.sum_univ_three]
  fun_prop

private theorem pd_head {q : X → ℝ} {b : I → X → ℝ}
    (hq : ContDiff ℝ 2 q) (hb : ∀ i, ContDiff ℝ 2 (b i)) (i : I) (x : X) :
    pd i (head q b) x = pd i q x + ∑ j, b j x * pd i (b j) x := by
  have hh (z : ℝ) : HasDerivAt (fun s : ℝ => s^2 / 2) z z := by
    convert ((hasDerivAt_id z).pow 2).div_const 2 using 1 <;> first | rfl | simp <;> ring
  have hj (j : I) : HasFDerivAt (fun y => (b j y)^2 / 2)
      (b j x • fderiv ℝ (b j) x) x :=
    (hh (b j x)).comp_hasFDerivAt x ((hb j).differentiable (by norm_num) x).hasFDerivAt
  have hf : fderiv ℝ (head q b) x =
      fderiv ℝ q x + ∑ j, b j x • fderiv ℝ (b j) x :=
    (((hq.differentiable (by norm_num) x).hasFDerivAt).add (fd_sum hj)).fderiv
  simp [pd, hf, Fin.sum_univ_three, smul_eq_mul]

private theorem pd2_head {q : X → ℝ} {b : I → X → ℝ}
    (hq : ContDiff ℝ 2 q) (hb : ∀ i, ContDiff ℝ 2 (b i)) (i : I) (x : X) :
    pd i (pd i (head q b)) x = pd i (pd i q) x +
      ∑ j, ((pd i (b j) x)^2 + b j x * pd i (pd i (b j)) x) := by
  have heq : pd i (head q b) = fun y => pd i q y + ∑ j, b j y * pd i (b j) y :=
    funext (pd_head hq hb i)
  have hj (j : I) := ((hb j).differentiable (by norm_num) x).hasFDerivAt.mul
    (((pd_smooth (hb j) i).differentiable (by norm_num) x).hasFDerivAt)
  have hf := (((pd_smooth hq i).differentiable (by norm_num) x).hasFDerivAt).add (fd_sum hj)
  rw [heq]
  change fderiv ℝ (fun y => pd i q y + ∑ j, b j y * pd i (b j) y) x (e i) = _
  rw [show fderiv ℝ (fun y => pd i q y + ∑ j, b j y * pd i (b j) y) x = _ from hf.fderiv]
  simp [Fin.sum_univ_three, pd, smul_eq_mul] <;> ring

private theorem lap_eq_hessian_trace {g : X → ℝ} (hg : ContDiff ℝ 2 g) (x : X) :
    lap g x = ∑ i : I, fderiv ℝ (fderiv ℝ g) x (e i) (e i) := by
  apply Finset.sum_congr rfl
  intro i _
  have h := (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp x
    (((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt)
  have heq : fderiv ℝ (pd i g) x = _ := h.fderiv
  change fderiv ℝ (pd i g) x (e i) = _
  rw [heq]
  rfl

set_option maxHeartbeats 1200000 in
theorem stationary_head_identity {q : X → ℝ} {b : I → X → ℝ}
    (hq : ContDiff ℝ 2 q) (hb : ∀ i, ContDiff ℝ 2 (b i)) (x : X)
    (hm : ∀ j, lap (b j) x = adv b (b j) x + pd j q x)
    (hp : lap q x = -(∑ i, ∑ j, pd i (b j) x * pd j (b i) x)) :
    (∑ i : I, fderiv ℝ (fderiv ℝ (head q b)) x (e i) (e i)) -
      fderiv ℝ (head q b) x (∑ i, b i x • e i) =
      (∑ i, ∑ j, (pd i (b j) x - pd j (b i) x)^2) / 2 := by
  rw [← lap_eq_hessian_trace (head_smooth hq hb)]
  have hadv : fderiv ℝ (head q b) x (∑ i, b i x • e i) = adv b (head q b) x := by
    simp [adv, pd, map_sum, smul_eq_mul]
  rw [hadv]
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  simp only [lap, adv, pd2_head hq hb, pd_head hq hb, Fin.sum_univ_three] at hp h0 h1 h2 ⊢
  linear_combination hp + b 0 x * h0 + b 1 x * h1 + b 2 x * h2

end BalancedHead
```
