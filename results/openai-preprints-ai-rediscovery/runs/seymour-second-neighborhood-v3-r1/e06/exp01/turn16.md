```lean
namespace CyclePathPrices

-- Projection of a nonzero G-d dual in the cycle-and-path family.
-- u is cycle mass at 0; c and s are the top and bottom of the
-- remaining monotone cycle segment. b is mass at the final path
-- vertex, P at all earlier path vertices, and q at the other head.
structure Slice (h k : ℚ) where
  u : ℚ
  c : ℚ
  s : ℚ
  b : ℚ
  P : ℚ
  q : ℚ
  net : ℚ
  incoming : ℚ
  u0 : 0 ≤ u
  s0 : 0 ≤ s
  b0 : 0 ≤ b
  monotone : s ≤ c
  closeCycle : c ≤ u + b
  positive : 0 < u + b + c - s
  pathMass : (k - 1) * (u + b + c - s) ≤ P
  headCap : q ≤ u + b + c
  cycleNet : 2 * s - c ≤ net
  cycleIn : incoming ≤ (h + 1) * c

def rd {h k : ℚ} (a : Slice h k) : ℚ := a.net + a.P + a.b - a.q
def rv {h k : ℚ} (a : Slice h k) : ℚ :=
  a.u + a.c - a.s - a.incoming - a.P + a.b

theorem rd_pos {h k : ℚ} (hk : 4 < k) (a : Slice h k) : 0 < rd a := by
  let L := a.u + a.b + a.c - a.s
  have hL : 0 < L := a.positive
  have h₁ : a.c - a.s ≤ L := by dsimp [L]; linarith [a.u0, a.b0]
  have h₂ : a.u ≤ L := by dsimp [L]; linarith [a.b0, a.monotone]
  have h₃ : (k - 1) * L ≤ a.P := a.pathMass
  unfold rd
  nlinarith only [mul_pos (sub_pos.mpr hk) hL, h₁, h₂, h₃, a.headCap, a.cycleNet]

theorem boundary_nonneg {h k : ℚ} (hh : 2 ≤ h) (hk : k = 3*h + 8)
    (a : Slice h k) :
    0 ≤ (1 + (h + 1)/(k - 2)) * rd a + rv a := by
  let m := (h + 1)/(k - 2)
  have hk' : 0 < k - 2 := by linarith
  have hm : 0 < m := div_pos (by linarith) hk'
  have hm' : m ≤ 1 := (div_le_iff₀ hk').mpr (by linarith)
  have eqm : m * (k - 2) = h + 1 := div_mul_cancel₀ _ hk'.ne'
  have coef : 0 ≤ m * (k - 3) - 1 := by linarith only [eqm, hm', hh]
  let L := a.u + a.b + a.c - a.s
  have p₁ := mul_nonneg (show 0 ≤ 1 + m by linarith)
    (sub_nonneg.mpr a.cycleNet)
  have p₂ := sub_nonneg.mpr a.cycleIn
  have p₃ := mul_nonneg (show 0 ≤ 1 + m by linarith) (sub_nonneg.mpr a.headCap)
  have p₄ := mul_nonneg hm.le (sub_nonneg.mpr a.pathMass)
  have p₅ := mul_nonneg (mul_nonneg hm.le hk'.le) (sub_nonneg.mpr a.closeCycle)
  have p₆ := mul_nonneg coef (sub_nonneg.mpr a.monotone)
  have p₇ := mul_nonneg (show 0 ≤ 1 + m by linarith) a.b0
  have p₈ := congrArg (fun w : ℚ => w * a.c) eqm
  change 0 ≤ (1 + m) * rd a + rv a
  unfold rd rv
  linarith only [p₁,p₂,p₃,p₄,p₅,p₆,p₇,p₈]

-- This projection is attained: every cycle vertex and every nonfinal
-- path vertex has mass one, the final path vertex zero, the head two.
def boundaryRay (h k : ℚ) : Slice h k where
  u := 1
  c := 1
  s := 1
  b := 0
  P := k - 1
  q := 2
  net := 1
  incoming := h + 1
  u0 := by norm_num
  s0 := by norm_num
  b0 := by norm_num
  monotone := le_rfl
  closeCycle := by norm_num
  positive := by norm_num
  pathMass := by norm_num
  headCap := by norm_num
  cycleNet := by norm_num
  cycleIn := by simp

theorem exact_threshold {h k t : ℚ} (hh : 2 ≤ h) (hk : k = 3*h + 8) :
    (∀ a : Slice h k, 0 < t * rd a + rv a) ↔ 1 + (h + 1)/(k - 2) < t := by
  let w := 1 + (h + 1)/(k - 2)
  have hk' : 0 < k - 2 := by linarith
  have hb : w * (k - 2) = k + h - 1 := by
    dsimp [w]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hk'.ne']
    ring
  constructor
  · intro test
    have H := test (boundaryRay h k)
    have hd : rd (boundaryRay h k) = k - 2 := by unfold rd boundaryRay; dsimp; ring
    have hv : rv (boundaryRay h k) = -(k + h - 1) := by unfold rv boundaryRay; dsimp; ring
    rw [hd, hv] at H
    change w < t
    by_contra! h
    linarith only [H,hb,mul_le_mul_of_nonneg_right h hk'.le]
  · intro ht a
    have H : 0 ≤ w * rd a + rv a := boundary_nonneg hh hk a
    have hd := rd_pos (by linarith : 4 < k) a
    change w < t at ht
    linarith only [H,mul_lt_mul_of_pos_right ht hd]

-- The common cone has projected rays (u+b,-h*u), 0 ≤ b ≤ u.
theorem enlarged_threshold {h k t : ℚ} (hh : 2 ≤ h) (hk : k = 3*h + 8) :
    ((∀ a : Slice h k, 0 < t * rd a + rv a) ∧
      ∀ u b : ℚ, 0 < u → 0 ≤ b → b ≤ u → 0 < t * (u + b) - h * u) ↔ h < t := by
  constructor
  · intro H
    linarith only [H.2 1 0 (by norm_num) le_rfl (by norm_num)]
  · intro ht
    have hk' : 0 < k - 2 := by linarith
    have hm : (h + 1)/(k - 2) ≤ 1 := (div_le_iff₀ hk').mpr (by linarith)
    refine ⟨(exact_threshold hh hk).mpr (by linarith), ?_⟩
    intro u b hu hb _
    linarith only [mul_pos (sub_pos.mpr ht) hu, mul_nonneg (by linarith : 0 ≤ t) hb]

end CyclePathPrices
```
