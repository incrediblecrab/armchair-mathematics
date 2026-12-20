import Mathlib

/-! # The relaxed "algebraic lemma" of arXiv:2610.02625 (Suppl. S6, p. 20) is false at N′ = 9

Liu, Wang and Ma, *Gaussian Fisher information is superadditive*, p. 20: "For N′ ≥ 4, Proposition 1 rests on one algebraic
lemma, Eq. (S33) under Σᵢ Qᵢ = I and Eqs. (S31)–(S32)", with Qᵢ = YᵢᵀYᵢ for an orthonormal 2N′ × N′ matrix Y.
`RelaxedLemma n` states that lemma at N′ = n; `not_relaxedLemma_nine` refutes it with an explicit rational Y at N′ = 9.
This does not touch Eq. (S33) for physical (Lagrangian) networks, which is proved separately.
Lean statement and proof: Claude Opus 5.5, December 19, 2026. -/

open Matrix Finset

namespace RelaxedS33

/-- Γ(ν) = min{2ν², (ν + 1)²}, arXiv:2610.02625, Eq. (S19). -/
noncomputable def Γ (ν : ℝ) : ℝ := min (2 * ν ^ 2) ((ν + 1) ^ 2)

variable {n : ℕ}

/-- The 2 × N′ block Yᵢ of the rows of mode i (row (i, r) is quadrature r of mode i). -/
def blk (Y : Matrix (Fin n × Fin 2) (Fin n) ℝ) (i : Fin n) : Matrix (Fin 2) (Fin n) ℝ :=
  fun r k => Y (i, r) k

/-- Qᵢ = Yᵢᵀ Yᵢ. -/
def Qop (Y : Matrix (Fin n × Fin 2) (Fin n) ℝ) (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  (blk Y i)ᵀ * blk Y i

/-- The Gram matrix Q_ij = Tr(Qᵢ Qⱼ). -/
def Qg (Y : Matrix (Fin n × Fin 2) (Fin n) ℝ) (i j : Fin n) : ℝ := trace (Qop Y i * Qop Y j)

/-- αᵢβᵢ: the nonzero eigenvalues αᵢ ≥ βᵢ of Qᵢ = YᵢᵀYᵢ are the eigenvalues of the 2 × 2 matrix YᵢYᵢᵀ,
whose product is its determinant. -/
def ab (Y : Matrix (Fin n × Fin 2) (Fin n) ℝ) (i : Fin n) : ℝ := det (blk Y i * (blk Y i)ᵀ)

/-- (1 − αᵢ)(1 − βᵢ) = det(1 − YᵢYᵢᵀ). -/
def ab' (Y : Matrix (Fin n × Fin 2) (Fin n) ℝ) (i : Fin n) : ℝ := det (1 - blk Y i * (blk Y i)ᵀ)

/-- ν′ᵢ = min_{j ≠ i} νⱼ. -/
noncomputable def νmin (ν : Fin n → ℝ) (i : Fin n) : ℝ := ⨅ j : {j : Fin n // j ≠ i}, ν j

/-- The relaxed lemma of arXiv:2610.02625, Suppl. S6, p. 20: Eq. (S33), Q ⪯ 2(4 − 2√2)G with G = diag(νᵢ²/Γ(νᵢ)),
for every orthonormal 2N′ × N′ matrix Y (so Σᵢ Qᵢ = YᵀY = I) satisfying only Eqs. (S31)–(S32). -/
def RelaxedLemma (n : ℕ) : Prop :=
  ∀ (ν : Fin n → ℝ) (Y : Matrix (Fin n × Fin 2) (Fin n) ℝ),
    (∀ i, 1 ≤ ν i) → Yᵀ * Y = 1 →
    (∀ i, 2 * ab Y i / ν i ≤ ∑ j ∈ univ.erase i, Qg Y i j / ν j) →
    (∀ i, νmin ν i * Real.sqrt (ab Y i) ≤ ν i * Real.sqrt (ab' Y i)) →
    ∀ x : Fin n → ℝ, ∑ i, ∑ j, x i * x j * Qg Y i j ≤
      2 * (4 - 2 * Real.sqrt 2) * ∑ i, ν i ^ 2 / Γ (ν i) * x i ^ 2

theorem trace_gram (A B : Matrix (Fin 2) (Fin n) ℝ) :
    trace (Aᵀ * A * (Bᵀ * B)) = ∑ r, ∑ s, (∑ k, A r k * B s k) ^ 2 := by
  have h1 : Aᵀ * A * (Bᵀ * B) = Aᵀ * (A * Bᵀ * B) := by simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm]
  have h2 : A * Bᵀ * B * Aᵀ = (A * Bᵀ) * (A * Bᵀ)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
  rw [h2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

theorem Qg_eq (Y : Matrix (Fin n × Fin 2) (Fin n) ℝ) (i j : Fin n) :
    Qg Y i j = ∑ r, ∑ s, (∑ k, Y (i, r) k * Y (j, s) k) ^ 2 := by
  unfold Qg Qop
  exact trace_gram (blk Y i) (blk Y j)

theorem ab_eq (Y : Matrix (Fin n × Fin 2) (Fin n) ℝ) (i : Fin n) :
    ab Y i = (∑ k, Y (i, 0) k * Y (i, 0) k) * (∑ k, Y (i, 1) k * Y (i, 1) k)
      - (∑ k, Y (i, 0) k * Y (i, 1) k) * (∑ k, Y (i, 1) k * Y (i, 0) k) := by
  simp [ab, Matrix.det_fin_two, Matrix.mul_apply, blk]

theorem ab'_eq (Y : Matrix (Fin n × Fin 2) (Fin n) ℝ) (i : Fin n) :
    ab' Y i = (1 - ∑ k, Y (i, 0) k * Y (i, 0) k) * (1 - ∑ k, Y (i, 1) k * Y (i, 1) k)
      - (∑ k, Y (i, 0) k * Y (i, 1) k) * (∑ k, Y (i, 1) k * Y (i, 0) k) := by
  simp [ab', Matrix.det_fin_two, Matrix.mul_apply, blk, Matrix.sub_apply]

theorem νmin_le (ν : Fin n → ℝ) (i j : Fin n) (h : j ≠ i) : νmin ν i ≤ ν j := by
  unfold νmin
  exact ciInf_le (f := fun j : {j : Fin n // j ≠ i} => ν j) (Set.finite_range _).bddBelow ⟨j, h⟩

theorem s32_of_sq {a a' v vm : ℝ} (hvm : vm ≤ 1) (hv : 0 ≤ v) (h : a ≤ v ^ 2 * a') :
    vm * Real.sqrt a ≤ v * Real.sqrt a' := by
  have h1 : vm * Real.sqrt a ≤ Real.sqrt a := by
    have := Real.sqrt_nonneg a
    nlinarith
  have h2 : Real.sqrt a ≤ Real.sqrt (v ^ 2 * a') := Real.sqrt_le_sqrt h
  have h3 : Real.sqrt (v ^ 2 * a') = v * Real.sqrt a' := by
    rw [Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv]
  linarith

/-- A ≤ (8 − 4√2)B fails as soon as 2(4B)² > (8B − A)² with 8B − A ≥ 0 and B > 0. -/
theorem viol_of {A B : ℝ} (hB : 0 < B) (h0 : 0 ≤ 8 * B - A) (h : (8 * B - A) ^ 2 < 2 * (4 * B) ^ 2) :
    2 * (4 - 2 * Real.sqrt 2) * B < A := by
  have hs : (8 * B - A) / (4 * B) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (div_nonneg h0 (by linarith))]
    rw [div_pow, div_lt_iff₀ (by positivity)]
    linarith
  rw [div_lt_iff₀ (by linarith)] at hs
  nlinarith


/-! ## The witness at N′ = 9: modes 0–4 have ν = 1, modes 5–8 have ν = 132²/85² < 1 + √2 -/

def tbl : Fin 9 → Fin 2 → Fin 9 → ℚ := ![
  ![![-7383474537901067713513415/27486987638336031665765293, -480472097107141655238000/27486987638336031665765293, -5276195228667804620294500/27486987638336031665765293, -832104362212551318654750/27486987638336031665765293, -2434359505420075260208250/27486987638336031665765293, -2705278701034891182584000/27486987638336031665765293, 152556891693104427225250/27486987638336031665765293, -9874885700238136699675750/27486987638336031665765293, -13856809403622587118750/175076354384305934176849], ![-1157494649089313502312000/27486987638336031665765293, -10827275045522030629232165/27486987638336031665765293, 665416436362785522912000/27486987638336031665765293, 77014353030860885064000/27486987638336031665765293, 418367605663175810370000/27486987638336031665765293, -17147605652578574551000/175076354384305934176849, -6367376454332263644666000/27486987638336031665765293, 366918589030668038754000/27486987638336031665765293, 86410629234043995791000/175076354384305934176849]],
  ![![-6237417801014719370480500/27486987638336031665765293, 5327876361916832977188000/27486987638336031665765293, -4937416254420884975957165/27486987638336031665765293, -884063305084693848458500/27486987638336031665765293, 1830495267261385291140500/27486987638336031665765293, 1604514828363395215086000/27486987638336031665765293, -3504187235011184907376500/27486987638336031665765293, 8070677446555965744048500/27486987638336031665765293, 56208158475978065138900/175076354384305934176849], ![7892664867649169681892250/27486987638336031665765293, 5128880675227055310936000/27486987638336031665765293, -1912073428193093683466500/27486987638336031665765293, -308440593849210634119665/27486987638336031665765293, 4170767593353354219889750/27486987638336031665765293, 2454400855789556126599750/27486987638336031665765293, -5122964001537764743588750/27486987638336031665765293, -6608458073956859642967750/27486987638336031665765293, 66931408593174500472650/175076354384305934176849]],
  ![![3853830160662508076895750/27486987638336031665765293, 1674489124070436519780000/27486987638336031665765293, -1287630578363337456115500/27486987638336031665765293, -221242926980511836727250/27486987638336031665765293, -12192368286877033693188415/27486987638336031665765293, -1584825530382846888029500/27486987638336031665765293, 3209573245855220582648250/27486987638336031665765293, 1152474173603638580105250/27486987638336031665765293, 72243349470760951448850/175076354384305934176849], ![-3505879016850087306741000/27486987638336031665765293, 6099862878509523431157000/27486987638336031665765293, 5159614896306117694814000/27486987638336031665765293, 835040655309466175812750/27486987638336031665765293, 2017231194455749111579500/27486987638336031665765293, -9791048843824371037113415/27486987638336031665765293, 365291103325443206038500/27486987638336031665765293, -1388918370035698698817500/27486987638336031665765293, 49658733693786451685500/175076354384305934176849]],
  ![![1603617175493809192137250/27486987638336031665765293, 2263750568576043577516000/27486987638336031665765293, 252912341034807715451500/27486987638336031665765293, 39953461798898392676250/27486987638336031665765293, -5124127270470346747485750/27486987638336031665765293, -3632538080754882642488500/27486987638336031665765293, -11027441088233848366338415/27486987638336031665765293, 1362499995700346298323750/27486987638336031665765293, -83788666651002892199850/175076354384305934176849], ![-5889688551786483088811750/27486987638336031665765293, 2041905161821273230496000/27486987638336031665765293, 5308749804491962785926500/27486987638336031665765293, 863640886801176324555250/27486987638336031665765293, -3953702538547126523292750/27486987638336031665765293, 9312471046687599987417500/27486987638336031665765293, -3213683756000082233386250/27486987638336031665765293, -3144126900784318716788415/27486987638336031665765293, 25451941803207928566950/175076354384305934176849]],
  ![![-534794037006176293750/670414332642342235750373, 276912516959234015000/670414332642342235750373, 33149540641377322128500/670414332642342235750373, 349078303688537859672250/670414332642342235750373, 178712336097831800250/670414332642342235750373, 151950856062905932500/670414332642342235750373, -699779143753502615250/670414332642342235750373, 1448257662643776476750/670414332642342235750373, 11930517620688383461/4270154984983071565289], ![4896388586319948308750/27486987638336031665765293, 3636632091921398328000/27486987638336031665765293, 10332956209687801047709500/27486987638336031665765293, -3681118671540876166736500/27486987638336031665765293, 5612905573345102700250/27486987638336031665765293, 8035426538640533993250/27486987638336031665765293, 7873786037309847780750/27486987638336031665765293, -21021080406776009651250/27486987638336031665765293, -280487165679300793850/175076354384305934176849]],
  ![![132/157, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 132/157, 0, 0, 0, 0, 0, 0, 0]],
  ![![0, 0, 132/157, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 132/157, 0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 132/157, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 132/157, 0, 0, 0]],
  ![![0, 0, 0, 0, 0, 0, 132/157, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 132/157, 0]]]
def νq : Fin 9 → ℚ := ![1, 1, 1, 1, 1, 17424/7225, 17424/7225, 17424/7225, 17424/7225]
def xq : Fin 9 → ℚ := ![52/125, 52/125, 52/125, 52/125, 17/100, 1, 141/250, 1, 1]

def Pq (i : Fin 9) (r : Fin 2) (j : Fin 9) (s : Fin 2) : ℚ := ∑ k, tbl i r k * tbl j s k
def Qq (i j : Fin 9) : ℚ := ∑ r, ∑ s, (Pq i r j s) ^ 2
def abq (i : Fin 9) : ℚ := Pq i 0 i 0 * Pq i 1 i 1 - Pq i 0 i 1 * Pq i 1 i 0
def abq' (i : Fin 9) : ℚ := (1 - Pq i 0 i 0) * (1 - Pq i 1 i 1) - Pq i 0 i 1 * Pq i 1 i 0
def Aq : ℚ := ∑ i, ∑ j, xq i * xq j * Qq i j
def Bq : ℚ := ∑ i, (1 / 2 : ℚ) * xq i ^ 2

theorem orth_q : ∀ k l : Fin 9, (∑ p : Fin 9 × Fin 2, tbl p.1 p.2 k * tbl p.1 p.2 l) = if k = l then 1 else 0 := by
  decide +kernel
theorem s31_q : ∀ i : Fin 9, 2 * abq i / νq i ≤ ∑ j ∈ univ.erase i, Qq i j / νq j := by
  decide +kernel
theorem s32_q : ∀ i : Fin 9, abq i ≤ νq i ^ 2 * abq' i := by
  decide +kernel
theorem nu_q : ∀ i : Fin 9, 1 ≤ νq i ∧ 2 * νq i ^ 2 ≤ (νq i + 1) ^ 2 := by
  decide +kernel
theorem nu_01 : νq 0 = 1 ∧ νq 1 = 1 := by
  decide +kernel
theorem viol_q : 0 < Bq ∧ 0 ≤ 8 * Bq - Aq ∧ (8 * Bq - Aq) ^ 2 < 2 * (4 * Bq) ^ 2 := by
  decide +kernel

noncomputable def Yw : Matrix (Fin 9 × Fin 2) (Fin 9) ℝ := fun p k => (tbl p.1 p.2 k : ℝ)
noncomputable def νw : Fin 9 → ℝ := fun i => (νq i : ℝ)
noncomputable def xw : Fin 9 → ℝ := fun i => (xq i : ℝ)

theorem P_cast (i : Fin 9) (r : Fin 2) (j : Fin 9) (s : Fin 2) :
    ∑ k, Yw (i, r) k * Yw (j, s) k = (Pq i r j s : ℝ) := by
  simp only [Yw, Pq]; push_cast; rfl

theorem Qg_w (i j : Fin 9) : Qg Yw i j = (Qq i j : ℝ) := by
  rw [Qg_eq]; simp only [P_cast, Qq]; push_cast; rfl

theorem ab_w (i : Fin 9) : ab Yw i = (abq i : ℝ) := by
  rw [ab_eq]; simp only [P_cast, abq]; push_cast; rfl

theorem ab'_w (i : Fin 9) : ab' Yw i = (abq' i : ℝ) := by
  rw [ab'_eq]; simp only [P_cast, abq']; push_cast; rfl

theorem one_le_νw (i : Fin 9) : 1 ≤ νw i := by
  have := (nu_q i).1; unfold νw; exact_mod_cast this

theorem g_half (i : Fin 9) : νw i ^ 2 / Γ (νw i) = 1 / 2 := by
  have h2 : 2 * (νw i) ^ 2 ≤ (νw i + 1) ^ 2 := by have := (nu_q i).2; unfold νw; exact_mod_cast this
  have h1 := one_le_νw i
  unfold Γ; rw [min_eq_left h2]; field_simp

theorem orth_w : Ywᵀ * Yw = 1 := by
  ext k l
  have h := orth_q k l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Yw, Matrix.one_apply]
  have h' : (∑ p : Fin 9 × Fin 2, (tbl p.1 p.2 k : ℝ) * (tbl p.1 p.2 l : ℝ)) = ((if k = l then 1 else 0 : ℚ) : ℝ) := by
    rw [← h]; push_cast; rfl
  rw [h']; split_ifs <;> simp

theorem νmin_le_one (i : Fin 9) : νmin νw i ≤ 1 := by
  by_cases hi : i = 0
  · subst hi
    have := νmin_le νw 0 1 (by decide)
    simpa [νw, nu_01.2] using this
  · have := νmin_le νw i 0 (fun h => hi h.symm)
    simpa [νw, nu_01.1] using this

/-- **The relaxed lemma fails at N′ = 9.** -/
theorem not_relaxedLemma_nine : ¬ RelaxedLemma 9 := by
  intro H
  have h := H νw Yw one_le_νw orth_w
    (fun i => by
      rw [ab_w]; simp only [Qg_w, νw]
      have := s31_q i
      exact_mod_cast this)
    (fun i => by
      rw [ab_w, ab'_w]
      have h0 : (0 : ℝ) ≤ νw i := le_trans zero_le_one (one_le_νw i)
      have hs : (abq i : ℝ) ≤ νw i ^ 2 * (abq' i : ℝ) := by
        have := s32_q i; unfold νw; exact_mod_cast this
      exact s32_of_sq (νmin_le_one i) h0 hs)
    xw
  simp only [Qg_w, g_half] at h
  have hA : ∑ i, ∑ j, xw i * xw j * (Qq i j : ℝ) = (Aq : ℝ) := by simp only [xw, Aq]; push_cast; rfl
  have hB : ∑ i, (1 / 2 : ℝ) * xw i ^ 2 = (Bq : ℝ) := by simp only [xw, Bq]; push_cast; rfl
  rw [hA, hB] at h
  obtain ⟨h1, h2, h3⟩ := viol_q
  have key := viol_of (A := (Aq : ℝ)) (B := (Bq : ℝ)) (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3)
  linarith

/-- The lemma as the paper invokes it, for every N′ ≥ 4, is therefore false. -/
theorem not_forall_relaxedLemma : ¬ ∀ n, 4 ≤ n → RelaxedLemma n :=
  fun H => not_relaxedLemma_nine (H 9 (by norm_num))

end RelaxedS33

#print axioms RelaxedS33.not_relaxedLemma_nine
#print axioms RelaxedS33.not_forall_relaxedLemma
