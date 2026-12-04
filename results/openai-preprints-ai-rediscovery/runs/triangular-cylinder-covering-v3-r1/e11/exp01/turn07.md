```lean
structure SweepBounds (U V g C L M : ℝ) : Prop where
  upos : 0 < U
  vpos : 0 < V
  ucap : U ≤ 1
  vcap : V ≤ 1
  detpos : 0 < U*V-g^2
  cnonneg : 0 ≤ C
  diam : 4*C ≤ 4-(U+V+2*|g|)
  cs : ∀ a b : ℝ, (a*L+b*M)^2 ≤ C*(a^2*U+2*a*b*g+b^2*V)

def sweepOctagon (A B g h S T : ℝ) : Prop :=
  (∀ i : ℝ, i^2 = 1 → i*S ≤ A) ∧
  (∀ j : ℝ, j^2 = 1 → j*T ≤ B) ∧
  ∀ i j : ℝ, i^2 = 1 → j^2 = 1 →
    i*B*S+j*A*T ≤ A*B+i*j*g+h

theorem sweep_octagon_origin {U V g C L M A B h : ℝ}
    (H : SweepBounds U V g C L M) (hA : 0 < A) (hB : 0 < B)
    (hs : A+B=2) (ha : A^2=U+h) (hb : B^2=V+h) (hh : 0 ≤ h) :
    sweepOctagon A B g h (-L) (-M) := by
  have hc : C ≤ 1 := by linarith only [H.diam,H.upos,H.vpos,abs_nonneg g]
  have axis (D w Z i : ℝ) (hD : 0 ≤ D) (hZ : 0 < Z)
      (hz : Z^2=D+h) (hw : (i*w)^2 ≤ C*D) : i*(-w) ≤ Z := by
    by_contra! hn
    have hp : 0 < i*(-w)+Z := by linarith only [hn,hZ]
    nlinarith only [mul_pos (sub_pos.mpr hn) hp,hw,hz,hh,
      mul_le_mul_of_nonneg_right hc hD]
  refine ⟨fun i hi => axis U L A i H.upos.le hA ha (by simpa [hi] using H.cs i 0),
    fun j hj => axis V M B j H.vpos.le hB hb (by simpa [hj] using H.cs 0 j),?_⟩
  intro i j hi hj
  let k := i*j*g
  let D := A*B+k+h
  have hi' : |i|=1 := by rw [← Real.sqrt_sq_eq_abs,hi,Real.sqrt_one]
  have hj' : |j|=1 := by rw [← Real.sqrt_sq_eq_abs,hj,Real.sqrt_one]
  have hkabs : |k|=|g| := by simp [k,abs_mul,hi',hj']
  have hk : -|g| ≤ k := hkabs ▸ neg_abs_le k
  have hs2 : (A+B)^2=4 := by rw [hs]; norm_num
  have hbudget : 2*C ≤ D := by
    dsimp only [D]
    nlinarith only [H.diam,hk,hs2,ha,hb]
  have hD : 0 ≤ D := by linarith only [H.cnonneg,hbudget]
  have hAB : A*B ≤ 1 := by nlinarith only [hs2,sq_nonneg (A-B)]
  have he : B^2*U+2*A*B*k+A^2*V = 2*A*B*D-4*h := by
    calc
      _ = 2*A*B*D-h*(A+B)^2 := by
        rw [show U=A^2-h by linarith only [ha],show V=B^2-h by linarith only [hb]]
        dsimp only [D]
        ring
      _ = _ := by rw [hs2]; ring
  have Hcs := H.cs (i*B) (j*A)
  simp only [mul_pow,hi,hj,one_mul] at Hcs
  have Hcs' : (i*B*L+j*A*M)^2 ≤ C*(B^2*U+2*A*B*k+A^2*V) := by
    dsimp only [k]
    linarith only [Hcs]
  rw [he] at Hcs'
  have Hsq : (i*B*L+j*A*M)^2 ≤ D^2 := by
    nlinarith only [Hcs',mul_nonneg H.cnonneg hh,
      mul_nonneg (sub_nonneg.mpr hbudget) (mul_nonneg (mul_pos hA hB).le hD),
      mul_nonneg (sub_nonneg.mpr hAB) (sq_nonneg D)]
  have habs : |i*B*L+j*A*M| ≤ D := by
    simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg hD] using Real.sqrt_le_sqrt Hsq
  change i*B*(-L)+j*A*(-M) ≤ D
  linarith only [(abs_le.mp habs).1]

theorem sweep_clip_eliminate (A B d e : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hs : A+B=2) :
    let lo := (|d|-1/2)/B
    let hi := (1/2-|e|)/A
    let r := max lo (min 0 hi)
    ((∃ s : ℝ, |d| ≤ 1/2+B*s ∧ |e| ≤ 1/2-A*s) ↔ A*|d|+B*|e| ≤ 1) ∧
    (A*|d|+B*|e| ≤ 1 → |d| ≤ 1/2+B*r ∧ |e| ≤ 1/2-A*r ∧
      ∀ s : ℝ, |d| ≤ 1/2+B*s → |e| ≤ 1/2-A*s → r^2 ≤ s^2) := by
  intro lo hi r
  have box (s : ℝ) :
      (|d| ≤ 1/2+B*s ∧ |e| ≤ 1/2-A*s) ↔ lo ≤ s ∧ s ≤ hi := by
    dsimp only [lo,hi]
    rw [div_le_iff₀ hB,le_div_iff₀ hA]
    constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith only [hl,hr]
  have diamond : lo ≤ hi ↔ A*|d|+B*|e| ≤ 1 := by
    dsimp only [lo,hi]
    rw [div_le_div_iff₀ hB hA]
    constructor <;> intro H <;> linarith only [H,hs]
  constructor
  · constructor
    · rintro ⟨s,h⟩
      exact diamond.mp ((box s).mp h).1.trans ((box s).mp h).2
    · intro h
      exact ⟨lo,(box lo).mpr ⟨le_rfl,diamond.mpr h⟩⟩
  · intro h
    have h₀ : lo ≤ hi := diamond.mpr h
    have hr : lo ≤ r ∧ r ≤ hi :=
      ⟨le_max_left _ _,max_le h₀ (min_le_right _ _)⟩
    refine ⟨((box r).mpr hr).1,((box r).mpr hr).2,?_⟩
    intro s hl hh
    obtain ⟨hls,hsh⟩ := (box s).mp ⟨hl,hh⟩
    by_cases hneg : hi ≤ 0
    · have heq : r=hi := by simp [r,min_eq_right hneg,max_eq_right h₀]
      rw [heq]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hsh)
        (show 0 ≤ -s-hi by linarith only [hsh,hneg])]
    · have hpos := le_of_lt (lt_of_not_ge hneg)
      by_cases hleft : lo ≤ 0
      · have heq : r=0 := by simp [r,min_eq_left hpos,max_eq_right hleft]
        rw [heq]
        simpa using sq_nonneg s
      · have hlpos := le_of_lt (lt_of_not_ge hleft)
        have heq : r=lo := by simp [r,min_eq_left hpos,max_eq_left hlpos]
        rw [heq]
        exact pow_le_pow_left₀ hlpos hls 2
```
