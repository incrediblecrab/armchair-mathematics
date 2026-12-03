REPORT:

For `0xe0ecea7f01a8c8f8`, the fractional-cover and Fourier-mask constraints are feasible **if and only if**
\[
\boxed{\frac{45}{64}\le \tau\le\frac9{11}}.
\]
Thus **\(3/4\) is the only feasible sampled budget**. The cover at \(3/4\) certifies all real weights simultaneously. The general variance-charging lemma and the gate-specific finite certificates compiled in Lean without `sorry`; the argument combining them is given below. **Neither `answer_P` nor `answer_notP` is proved.**

**An explicit cover.** Encode the gate as \(f(x)=1-2\,\mathrm{bit}(\mathrm{word},x\mathbin{\mathrm{xor}}24)\). The input flip aligns all six singleton coefficients to \(1/4\) and can be undone on every face. The mean is zero. The remaining nonzero coefficients are \(-1/4\) at the ten masks
\[
7,14,21,25,26,35,41,44,50,52.
\]
Each coordinate occurs in five of these masks, so their uniform mixture has \(q_i=1/2\).

For a face \(F\), let \(d\) be its codimension, \(s\) the sum of its fixed spins, and \(\mu=\mathbb E[f\mid F]\). The table gives **per-face** probabilities for two covers; all unlisted faces have probability zero.

| \(d\) | \(\lvert s\rvert\) | \(\mu^2\) | \(\mu s\) | Number of faces | Lower cover \(320w_F\) | Upper cover \(180w_F\) |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | 1 | 0 | 20 |
| 3 | 3 | 9/16 | 9/4 | 20 | 4 | 2 |
| 4 | 2 | 1 | 2 | 60 | 2 | 1 |
| 4 | 0 | 0 | 0 | 60 | 1 | 0 |
| 5 | 1 | 1 | 1 | 60 | 1 | 1 |

Write \(b_{Fi}\) for the fixed spin at \(i\), or zero if \(i\) is free. For both covers the kernel checked
\(\sum_{F\ni x}2^{d(F)}w_F=1\) at **every point**, and \(\sum_F w_F\mu_F b_{Fi}=1/4\) at **every coordinate**. Writing \(V=\sum_F w_F\mu_F^2\), \(h_i=\sum_F w_F b_{Fi}^2\), and \(D=\sum_i h_i\), the two covers have respectively
\[
(V,h_i,D)=
(45/64,21/32,63/16),\qquad (19/24,11/18,11/3).
\]
In particular, at \(\tau=3/4\) the lower cover has \(V<\tau\) and \(\tau h_i=63/128<q_i\).

**Why this certifies all weights.** Draw a face with probability \(w_F\), then a uniform point in it. The pointwise cover equation makes the resulting point uniform on the cube. Conditional on the face, its coordinates are independent with means \(b_{Fi}\); consequently \(\mathbb E[b_{Fi}]=0\) and \(\mathbb E[b_{Fi}b_{Fj}]=0\) for \(i\ne j\). For any real \(r_i\), aggregate correlation preservation and Cauchy–Schwarz now give
\[
\left(\sum_i\widehat f(\{i\})r_i\right)^2
=\left(\mathbb E\left[\mu_F\sum_i b_{Fi}r_i\right]\right)^2
\le V\sum_i h_i r_i^2
\le\sum_i q_i r_i^2
\le\max_{\widehat f(S)\ne0}\sum_{i\in S}r_i^2.
\]
For a gate of nonzero mean, centering \(\mu_F\) leaves the correlations unchanged because \(\mathbb E[b_{Fi}]=0\). No per-face vanishing of free-coordinate correlations is required.

**Why the interval is exact.** Let \(j(x)=\min(|x|,6-|x|)\). With the entries of each vector indexed by \(j=0,1,2,3\), set
\[
A=(-5/2,-3,-1,1),\quad B=(8,-78,0,46),\quad T=(-112,-208,0,136).
\]
The following inequalities were kernel-checked on all 729 faces, with \(E_F\) denoting uniform expectation in the face:
\[
\mu^2\ge E_F A+\mu s,\qquad
9d\ge E_F B+22\mu s,\qquad
17d\ge E_F T+69\mu s-52\mu^2.
\]
The uniform means of \(A,B,T\) are \(-51/64,0,0\). Pointwise covering preserves those means, and aggregate preservation gives \(\sum_F w_F\mu_Fs_F=6/4\). Averaging the cuts therefore yields
\[
V\ge45/64,\qquad D\ge11/3,\qquad 34D+104V\ge207.
\]
Every support mask has at most three coordinates, so the caps imply \(\tau D\le\sum_i q_i\le3\). This forces both claimed endpoints.

For sufficiency between \(45/64\) and \(19/24\), interpolate the two tabulated distributions to obtain \(V=\tau\), equal \(h_i=D/6\), and \(D=(207-104\tau)/34\). The derivative of \(\tau D\) is at least \(127/102>0\) on this interval, and its upper-end value is \((19/24)(11/3)=209/72<3\). Hence every coordinate cap holds. From \(19/24\) through \(9/11\), keep the upper cover unchanged. The cuts also show that the minimum possible \(VD\) is \(2835/1024\), attained by the lower cover.

The line thus succeeds for the proposed gate, including at a budget where the tree charge did not suffice. What is missing for `answer_P` is an existence argument for covers and compatible support mixtures for **arbitrary** Boolean gates. Infeasibility outside the interval is a limitation of this certificate, not a counterexample to \(P\).

**Checked Lean text.** The reusable results below are `variance_charge` and `supportMixOfCharge`; the latter requires preservation and caps only on active singletons.

```lean
namespace CylinderCharge

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def density (b : ι → ℝ) (x : Cube ι) : ℝ :=
  ∏ i, (1 + b i * sign (x i))

private theorem prod_mask [DecidableEq ι] (s : Finset ι) (g : ι → ℝ) :
    (∏ i, if i ∈ s then g i else 1) = ∏ i ∈ s, g i := by
  calc
    _ = ∏ i ∈ s, (if i ∈ s then g i else 1) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ s)
      intro i _ hi
      exact if_neg hi
    _ = _ := Finset.prod_congr rfl (fun i hi => if_pos hi)

theorem density_character [DecidableEq ι] (b : ι → ℝ) (s : Finset ι) :
    average (fun x => density b x * character s x) = ∏ i ∈ s, b i := by
  classical
  have bit (i : ι) :
      (∑ a : Bool, (1 + b i * sign a) * (if i ∈ s then sign a else 1)) =
        2 * (if i ∈ s then b i else 1) := by
    by_cases h : i ∈ s <;> simp [sign, h] <;> ring
  have hs : (∑ x : Cube ι, density b x * character s x) =
      (2 : ℝ) ^ Fintype.card ι * ∏ i ∈ s, b i := by
    calc
      _ = ∑ x : Cube ι, ∏ i,
            ((1 + b i * sign (x i)) * (if i ∈ s then sign (x i) else 1)) := by
        simp only [density, character, Finset.prod_mul_distrib, prod_mask]
      _ = ∏ i, ∑ a : Bool,
            ((1 + b i * sign a) * (if i ∈ s then sign a else 1)) := by
        rw [Fintype.prod_sum]
      _ = _ := by simp only [bit, Finset.prod_mul_distrib, Finset.prod_const,
                              Finset.card_univ, prod_mask]
  have hc : (Fintype.card (Cube ι) : ℝ) = 2 ^ Fintype.card ι := by
    simp [Cube, Fintype.card_pi]
  rw [average, hs, hc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

private theorem avg_mix {α : Type*} [Fintype α] (w : κ → ℝ) (g : κ → α → ℝ) :
    average (fun x => ∑ k, w k * g k x) = ∑ k, w k * average (g k) := by
  classical
  unfold average
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum]
  ring

theorem cover_moment [DecidableEq ι] (w : κ → ℝ) (b : κ → ι → ℝ)
    (cover : ∀ x, ∑ k, w k * density (b k) x = 1) (s : Finset ι) :
    (∑ k, w k * ∏ i ∈ s, b k i) = ∏ _i ∈ s, (0 : ℝ) := by
  classical
  have point (x : Cube ι) : (∑ k, w k * (density (b k) x * character s x)) =
      density (fun _ => 0) x * character s x := by
    simp only [← mul_assoc, ← Finset.sum_mul, cover]
    simp [density]
  calc
    _ = ∑ k, w k * average (fun x => density (b k) x * character s x) := by
      simp only [density_character]
    _ = average (fun x => ∑ k, w k * (density (b k) x * character s x)) :=
      (avg_mix w (fun k x => density (b k) x * character s x)).symm
    _ = average (fun x => density (fun _ => 0) x * character s x) := by
      simp only [point]
    _ = _ := density_character _ _

private theorem mixed (w : κ → ℝ) (b : κ → ι → ℝ) (u : κ → ℝ) (r : ι → ℝ) :
    (∑ k, w k * (u k * (∑ i, b k i * r i))) =
      ∑ i, (∑ k, w k * (u k * b k i)) * r i := by
  classical
  calc
    _ = ∑ k, ∑ i, (w k * (u k * b k i)) * r i := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ i, ∑ k, (w k * (u k * b k i)) * r i := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_mul]

theorem variance_charge [DecidableEq ι] (w u : κ → ℝ) (b : κ → ι → ℝ)
    (r : ι → ℝ) (τ : ℝ) (hτ : 0 < τ) (hw : ∀ k, 0 ≤ w k)
    (cover : ∀ x, ∑ k, w k * density (b k) x = 1)
    (budget : (∑ k, w k * u k ^ 2) ≤ τ) :
    (∑ i, (∑ k, w k * (u k * b k i)) * r i) ^ 2 ≤
      τ * ∑ i, (∑ k, w k * b k i ^ 2) * r i ^ 2 := by
  classical
  let L (k : κ) := ∑ i, b k i * r i
  let z := ∑ i, (∑ k, w k * (u k * b k i)) * r i
  let H := ∑ i, (∑ k, w k * b k i ^ 2) * r i ^ 2
  have orth (i j : ι) (hij : i ≠ j) : (∑ k, w k * (b k i * b k j)) = 0 := by
    simpa [hij] using cover_moment w b cover {i,j}
  have row (i : ι) : (∑ k, w k * (b k i * L k)) =
      (∑ k, w k * b k i ^ 2) * r i := by
    rw [show (∑ k, w k * (b k i * L k)) = _ from mixed w b (fun k => b k i) r,
        Finset.sum_eq_single i]
    · simp [pow_two]
    · intro j _ hji
      simp [orth i j hji.symm]
    · simp
  have l2 : (∑ k, w k * L k ^ 2) = H := by
    calc
      _ = ∑ i, (∑ k, w k * (L k * b k i)) * r i := by
        simpa only [pow_two] using mixed w b L r
      _ = ∑ i, (∑ k, w k * (b k i * L k)) * r i := by
        simp only [mul_comm (L _) (b _ _)]
      _ = H := by simp only [row, H, pow_two, mul_assoc]
  have cross : (∑ k, w k * (u k * L k)) = z := mixed w b u r
  have pos : 0 ≤ z^2 * (∑ k, w k * u k ^ 2) - (2*z*τ)*z + τ^2*H := by
    calc
      0 ≤ ∑ k, w k * (z*u k - τ*L k)^2 :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)
      _ = ∑ k, ((z^2*(w k*u k^2) - (2*z*τ)*(w k*(u k*L k))) +
                τ^2*(w k*L k^2)) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                       ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, cross, l2]
  change z^2 ≤ τ*H
  apply le_of_mul_le_mul_left (a := τ) _ hτ
  nlinarith only [pos, mul_nonneg (sq_nonneg z) (sub_nonneg.mpr budget)]

end CylinderCharge

namespace CylinderCharge

noncomputable def supportMixOfCharge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Cube ι → ℝ} (p : Finset ι → ℝ) (q c h : ι → ℝ) (τ : ℝ)
    (hp : ∀ s, 0 ≤ p s) (hm : (∑ s, p s) = 1)
    (hs : ∀ s, p s ≠ 0 → fourierCoeff f s ≠ 0)
    (hin : ∀ i, q i = ∑ s : Finset ι, if i ∈ s then p s else 0)
    (keep : ∀ i, fourierCoeff f {i} ≠ 0 → c i = fourierCoeff f {i})
    (charge : ∀ r : ι → ℝ, (∑ i, c i * r i)^2 ≤ τ * ∑ i, h i * r i^2)
    (cap : ∀ i, fourierCoeff f {i} ≠ 0 → τ * h i ≤ q i) :
    FourierSupportMix f := by
  classical
  let a (i : ι) := fourierCoeff f {i}
  have hq (i : ι) : 0 ≤ q i := by
    rw [hin]
    apply Finset.sum_nonneg
    intro s _
    split_ifs
    · exact hp s
    · exact le_rfl
  have bound (r : ι → ℝ) : (∑ i, a i * r i)^2 ≤ ∑ i, q i * r i^2 := by
    let s (i : ι) := if a i = 0 then 0 else r i
    have rew : (∑ i, c i * s i) = ∑ i, a i * r i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases ha : a i = 0
      · simp [s, ha]
      · have hc : c i = a i := keep i ha
        simp [s, ha, hc]
    have H := charge s
    rw [rew, Finset.mul_sum] at H
    refine H.trans (Finset.sum_le_sum ?_)
    intro i _
    by_cases ha : a i = 0
    · simpa [s, ha] using mul_nonneg (hq i) (sq_nonneg (r i))
    · simpa only [s, if_neg ha, ← mul_assoc] using
        mul_le_mul_of_nonneg_right (cap i ha) (sq_nonneg (r i))
  let t (i : ι) := a i / q i
  have fac (i : ι) : a i = q i * t i := by
    by_cases hz : q i = 0
    · have H : a i ^ 2 ≤ q i := by
        simpa [pow_two, mul_ite, ite_mul] using
          bound (fun j => if j = i then 1 else 0)
      rw [hz] at H
      have hz2 := le_antisymm H (sq_nonneg (a i))
      rw [pow_two] at hz2
      have ha : a i = 0 := (mul_eq_zero.mp hz2).elim id id
      simp [ha, hz]
    · dsimp only [t]
      field_simp [hz] <;> ring
  have term (i : ι) : a i * t i = q i * t i^2 := by
    rw [fac i]
    ring
  have he := bound t
  simp only [term] at he
  refine { p := p, q := q, t := t, nonneg := hp, mass := hm,
           supported := hs, inclusion := hin, singleton_eq := fac, energy := ?_ }
  nlinarith only [he, sq_nonneg ((∑ i, q i * t i^2) - 1)]

end CylinderCharge
```

The gate certificates use integer arithmetic throughout. They check the raw Walsh sums, both primal covers, and all three facewise dual cuts; they do not depend on the LP solver.

```lean
namespace CylinderSix

def sum64 (g : ℕ → ℤ) : ℤ := ((List.range 64).map g).sum

def pc (x : ℕ) : ℕ := (List.range 6).countP (fun i => x.testBit i)

def paritySign (x : ℕ) : ℤ := if pc x % 2 = 0 then 1 else -1

def spinAt (x i : ℕ) : ℤ := if x.testBit i then -1 else 1

def gate (x : ℕ) : ℤ :=
  if (0xe0ecea7f01a8c8f8 : ℕ).testBit (x ^^^ 24) then -1 else 1

def triples : List ℕ := [7, 14, 21, 25, 26, 35, 41, 44, 50, 52]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem spectrum :
    (∀ m : Fin 64, (sum64 fun x => gate x * paritySign (x &&& m.val)) =
      (if pc m.val = 1 then 16 else if m.val ∈ triples then -16 else 0)) ∧
    (∀ i : Fin 6, triples.countP (fun m => m.testBit i.val) = 5) := by
  decide +kernel

def faceSum (g : ℕ → ℤ) (m v : ℕ) : ℤ :=
  sum64 fun x => if (x &&& m) = v then g x else 0

def size (m : ℕ) : ℤ := 2 ^ (6 - pc m)

def spins (m v : ℕ) : ℤ := (pc m : ℤ) - 2 * (pc v : ℤ)

def mean4 (m v : ℕ) : ℤ :=
  spins m v - (triples.map fun t =>
    if (t &&& m) = t then paritySign (v &&& t) else 0).sum

def layer (x : ℕ) : ℕ := min (pc x) (6 - pc x)

def vCut (x : ℕ) : ℤ :=
  match layer x with
  | 0 => -5
  | 1 => -6
  | 2 => -2
  | _ => 2

def dCut (x : ℕ) : ℤ :=
  match layer x with
  | 0 => 8
  | 1 => -78
  | 2 => 0
  | _ => 46

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem face_data :
    (sum64 vCut = -102 ∧ sum64 dCut = 0) ∧
    ∀ m v : Fin 64, (v.val &&& m.val) = v.val →
      let n := size m.val
      let u := mean4 m.val v.val
      let s := spins m.val v.val
      faceSum (fun _ => 1) m.val v.val = n ∧
      n * u = 4 * faceSum gate m.val v.val ∧
      8 * faceSum vCut m.val v.val + 4*n*u*s ≤ n*u^2 ∧
      4 * faceSum dCut m.val v.val + 22*n*u*s ≤ 36*(pc m.val : ℤ)*n := by
  decide +kernel

def mass (lower : Bool) (m v : ℕ) : ℤ :=
  let d := pc m
  let s := spins m v
  let u := mean4 m v
  if d = 0 then (if lower then 0 else 20)
  else if d = 3 ∧ s^2 = 9 ∧ u*s = 9 then (if lower then 4 else 2)
  else if d = 4 ∧ s^2 = 4 ∧ u*s = 8 then (if lower then 2 else 1)
  else if d = 4 ∧ s = 0 ∧ u = 0 then (if lower then 1 else 0)
  else if d = 5 ∧ s^2 = 1 ∧ u*s = 4 then 1
  else 0

def onFaces (g : ℕ → ℕ → ℤ) : ℤ :=
  sum64 fun m => sum64 fun v => if (v &&& m) = v then g m v else 0

def pointDensity (lower : Bool) (x : ℕ) : ℤ :=
  sum64 fun m => (2 : ℤ) ^ pc m * mass lower m (x &&& m)

def fixedMass (lower : Bool) (i : ℕ) : ℤ :=
  onFaces fun m v => if m.testBit i then mass lower m v else 0

def correlation4 (lower : Bool) (i : ℕ) : ℤ :=
  onFaces fun m v => if m.testBit i then mass lower m v * mean4 m v * spinAt v i else 0

def variance16 (lower : Bool) : ℤ :=
  onFaces fun m v => mass lower m v * (mean4 m v)^2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem endpoint_covers :
    onFaces (mass true) = 320 ∧ onFaces (mass false) = 180 ∧
    variance16 true = 3600 ∧ variance16 false = 2280 ∧
    (∀ x : Fin 64, pointDensity true x.val = 320 ∧ pointDensity false x.val = 180) ∧
    (∀ i : Fin 6, fixedMass true i.val = 210 ∧ correlation4 true i.val = 320 ∧
                  fixedMass false i.val = 110 ∧ correlation4 false i.val = 180) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem gate_trade_faces :
    let pc (x : ℕ) := (List.range 6).countP (fun i => x.testBit i)
    let sum64 (g : ℕ → ℤ) := ((List.range 64).map g).sum
    let cut (x : ℕ) : ℤ := match min (pc x) (6 - pc x) with
      | 0 => -112 | 1 => -208 | 2 => 0 | _ => 136
    let gate (x : ℕ) : ℤ :=
      if (0xe0ecea7f01a8c8f8 : ℕ).testBit (x ^^^ 24) then -1 else 1
    sum64 cut = 0 ∧ ∀ m v : Fin 64, (v.val &&& m.val) = v.val →
      let n : ℤ := 2 ^ (6 - pc m.val)
      let s : ℤ := (pc m.val : ℤ) - 2 * (pc v.val : ℤ)
      let u := sum64 fun x => if (x &&& m.val) = v.val then gate x else 0
      let k := sum64 fun x => if (x &&& m.val) = v.val then cut x else 0
      n*k + 69*n*u*s - 52*u^2 ≤ 17*(pc m.val : ℤ)*n^2 := by
  decide +kernel

theorem product_floor (V D : ℝ) (hv : 45/64 ≤ V) (hd : 11/3 ≤ D)
    (trade : 207 ≤ 34*D + 104*V) : 2835/1024 ≤ V*D := by
  by_cases mid : V ≤ 19/24
  · have h₁ := mul_nonneg (sub_nonneg.mpr hv)
        (show 0 ≤ 207 - 104*(V + 45/64) by linarith only [mid])
    have h₂ := mul_nonneg (show 0 ≤ V by linarith only [hv]) (sub_nonneg.mpr trade)
    nlinarith only [h₁, h₂]
  · calc
      _ ≤ (19/24 : ℝ)*(11/3) := by norm_num
      _ ≤ _ := mul_le_mul (le_of_lt (lt_of_not_ge mid)) hd (by norm_num)
        (by linarith only [hv])

end CylinderSix
```
