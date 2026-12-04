```lean
namespace AntipodalTrade

def ant {ι : Type*} (x : Cube ι) : Cube ι := fun i => !(x i)

private def pin {ι : Type*} (i : ι) (q : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  if x i then 0 else q x

private theorem pin_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (q : Cube ι → ℝ) (hq : ∀ x, q (cutToggle i x) = q x)
    (S : Finset ι) :
    fourierCoeff (pin i q) S = fourierCoeff q (S.erase i) / 2 := by
  let T := S.erase i
  have hn : i ∉ T := Finset.notMem_erase i S
  have ht (x : Cube ι) : character T (cutToggle i x) = character T x := by
    simpa [hn] using cut_toggle_char i T x
  have rep (x : Cube ι) :
      pin i q x * character S x = pin i q x * character T x := by
    by_cases h : i ∈ S
    · rw [ch_split h x]
      cases he : x i <;> simp [pin, sign, he, T]
    · simp [T, Finset.erase_eq_of_notMem h]
  let G (x : Cube ι) := pin i q x * character T x
  have pair (x : Cube ι) :
      G x + G (cutToggle i x) = q x * character T x := by
    dsimp only [G]
    rw [ht]
    have hi : cutToggle i x i = !(x i) := by simp [cutToggle]
    cases he : x i <;> simp [pin, hi, he, hq]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => pair x)
  rw [Finset.sum_add_distrib, (cutToggle i).sum_comp G] at hs
  rw [coeffAvg (inferInstance : Fintype (Cube ι)) (pin i q) S,
      coeffAvg (inferInstance : Fintype (Cube ι)) q (S.erase i)]
  unfold average
  simp_rw [rep]
  change _ * (∑ x, G x) = _ * (∑ x, q x * character T x) / 2
  rw [← hs]
  ring

private theorem free_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : Cube ι → ℝ) {i : ι} (hq : ∀ x, q (cutToggle i x) = q x)
    {S : Finset ι} (hi : i ∈ S) : fourierCoeff q S = 0 := by
  let G (x : Cube ι) := q x * character S x
  have h (x : Cube ι) : G (cutToggle i x) = -G x := by
    simp [G, hq, cut_toggle_char, hi]
  have e := (cutToggle i).sum_comp G
  simp_rw [h, Finset.sum_neg_distrib] at e
  have hz : ∑ x, G x = 0 := by linarith only [e]
  rw [coeffAvg (inferInstance : Fintype (Cube ι))]
  change _ * (∑ x, G x) = 0
  rw [hz, mul_zero]

private theorem ant_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : Cube ι → ℝ) (S : Finset ι) :
    fourierCoeff (fun x => q (ant x)) S = (-1 : ℝ)^S.card * fourierCoeff q S := by
  simpa [ant, delayReflect, character, sign] using
    (delay_reflect_laws q (fun _ => true)).2 S

private theorem cap_iff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (d : ℕ) :
    fourierDegree f ≤ d ↔ ∀ S : Finset ι, d < S.card → fourierCoeff f S = 0 := by
  classical
  constructor
  · intro hd S hs
    by_contra hn
    have hc : S.card ≤ fourierDegree f :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    omega
  · intro h
    apply Finset.sup_le
    intro S hS
    by_contra! hbig
    exact (Finset.mem_filter.mp hS).2 (h S hbig)

def extend {ι : Type*} (i j : ι) (h q : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  h x - 2 * pin i (pin j q) x + 2 * pin i (pin j q) (ant x)

/-- Choose an arbitrary subset of a parent's truth table and put `q = h` there,
zero elsewhere. Flip that subset on the `++` face and its antipode on `--`.
For an odd degree budget, legality is exactly one linear Fourier test on `q`;
the gain is linear in the same subset indicators. -/
theorem signed_subset_extension {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (h q : Cube ι → ℝ)
    (hb : IsBoolean h) (ho : ∀ x, h (ant x) = -h x)
    (hq : ∀ x, q x = 0 ∨ q x = h x)
    (fi : ∀ x, q (cutToggle i x) = q x) (fj : ∀ x, q (cutToggle j x) = q x)
    (d : ℕ) (hd : Odd d) (hh : fourierDegree h ≤ d) :
    let F := extend i j h q
    IsBoolean F ∧ average F = 0 ∧
    singletonSum F = singletonSum h - singletonSum q - 2 * average q ∧
    (fourierDegree F ≤ d ↔ fourierDegree q ≤ d - 1) ∧
    ∀ S : Finset ι, fourierCoeff F S = fourierCoeff h S -
      (1 - (-1 : ℝ)^S.card) / 2 * fourierCoeff q ((S.erase i).erase j) := by
  classical
  let c := pin i (pin j q)
  let F := extend i j h q
  have inv (x : Cube ι) : ant (ant x) = x := by funext a; simp [ant]
  have hF (x : Cube ι) : F (ant x) = -F x := by
    simp only [F, extend, inv, ho]
    ring
  have hpin (x : Cube ι) : pin j q (cutToggle i x) = pin j q x := by
    have e : cutToggle i x j = x j := by simp [cutToggle, hij]
    simp only [pin, e, fi]
  have cp (S : Finset ι) :
      fourierCoeff c S = fourierCoeff q ((S.erase i).erase j) / 4 := by
    change fourierCoeff (pin i (pin j q)) S = _
    rw [pin_coeff i _ hpin, pin_coeff j q fj]
    ring
  have cf (S : Finset ι) : fourierCoeff F S = fourierCoeff h S -
      (1 - (-1 : ℝ)^S.card) / 2 * fourierCoeff q ((S.erase i).erase j) := by
    have lin : fourierCoeff F S = fourierCoeff h S - 2 * fourierCoeff c S +
        2 * fourierCoeff (fun x => c (ant x)) S := by
      change fourierCoeff (fun x => h x - 2*c x + 2*c (ant x)) S = _
      simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average,
        add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      ring
    rw [lin, ant_coeff, cp]
    ring
  have dz : ∀ S : Finset ι, d < S.card → fourierCoeff h S = 0 :=
    (cap_iff h d).mp hh
  have ev {k : ℕ} (hk : Even k) : (-1 : ℝ)^k = 1 := by
    obtain ⟨v,hv⟩ := hk
    rw [show k = 2*v by omega, pow_mul]
    norm_num
  have od {k : ℕ} (hk : Odd k) : (-1 : ℝ)^k = -1 := by
    obtain ⟨v,hv⟩ := hk
    rw [show k = 2*v+1 by omega, pow_succ, pow_mul]
    norm_num
  obtain ⟨v,hv⟩ := hd
  refine ⟨?_, ?_, ?_, ?_, cf⟩
  · intro x
    have ai : ant x i = !(x i) := rfl
    have aj : ant x j = !(x j) := rfl
    rcases hq x with hx | hx <;> rcases hq (ant x) with hy | hy <;>
      rcases hb x with hhx | hhx <;> cases ei : x i <;> cases ej : x j <;>
      norm_num [extend, pin, ai, aj, ei, ej, hx, hy, ho x, hhx]
  · have e : average (fun x => F (ant x)) = average F := by
      simpa [ant, delayReflect] using (delay_reflect_laws F (fun _ => true)).1
    rw [funext hF] at e
    simp only [average, Finset.sum_neg_distrib, mul_neg] at e
    change average F = 0
    unfold average
    linarith only [e]
  · have qi : fourierCoeff q {i} = 0 := free_coeff q fi (Finset.mem_singleton_self i)
    have qj : fourierCoeff q {j} = 0 := free_coeff q fj (Finset.mem_singleton_self j)
    have emptyQ : fourierCoeff q ∅ = average q := by
      rw [coeffAvg (inferInstance : Fintype (Cube ι))]
      simp [character]
    have sing (a : ι) : fourierCoeff F {a} =
        fourierCoeff h {a} - fourierCoeff q {a} -
          (if a = i then average q else 0) - (if a = j then average q else 0) := by
      rw [cf]
      by_cases ha : a = i
      · subst a; simp [hij, qi, emptyQ] <;> ring
      by_cases he : a = j
      · subst a; simp [ha, hij, qj, emptyQ] <;> ring
      · have ei : i ∉ ({a} : Finset ι) := by simp [Ne.symm ha]
        have ej : j ∉ ({a} : Finset ι) := by simp [Ne.symm he]
        simp [Finset.erase_eq_of_notMem ei, Finset.erase_eq_of_notMem ej, ha, he] <;> ring
    change (∑ a, fourierCoeff F {a}) = _ 
    simp only [singletonSum, sing, Finset.sum_sub_distrib]
    simp <;> ring
  · change fourierDegree F ≤ d ↔ _
    constructor
    · intro hcap
      apply (cap_iff q _).mpr
      intro R hR
      by_cases hi : i ∈ R
      · exact free_coeff q fi hi
      by_cases hj : j ∈ R
      · exact free_coeff q fj hj
      have kill (S : Finset ι) (hs : d < S.card) (hs' : Odd S.card)
          (her : (S.erase i).erase j = R) : fourierCoeff q R = 0 := by
        have eqn := cf S
        rw [(cap_iff F d).mp hcap S hs, dz S hs, od hs', her] at eqn
        linarith only [eqn]
      rcases Nat.even_or_odd R.card with he | he
      · apply kill (insert i R)
        · rw [Finset.card_insert_of_notMem hi]; omega
        · rw [Finset.card_insert_of_notMem hi]
          obtain ⟨k,hk⟩ := he
          exact ⟨k, by omega⟩
        · simp [hi, hj]
      · have hn : i ∉ insert j R := by simp [hij, hi]
        apply kill (insert i (insert j R))
        · rw [Finset.card_insert_of_notMem hn, Finset.card_insert_of_notMem hj]; omega
        · rw [Finset.card_insert_of_notMem hn, Finset.card_insert_of_notMem hj]
          obtain ⟨k,hk⟩ := he
          exact ⟨k+1, by omega⟩
        · simp [hn, hj]
    · intro hcap
      apply (cap_iff F d).mpr
      intro S hS
      rw [cf, dz S hS]
      rcases Nat.even_or_odd S.card with he | he
      · rw [ev he]; ring
      · have loss (T : Finset ι) (a : ι) : T.card ≤ (T.erase a).card + 1 := by
          by_cases ha : a ∈ T
          · rw [Finset.card_erase_add_one ha]
          · rw [Finset.erase_eq_of_notMem ha]; omega
        obtain ⟨w,hw⟩ := he
        have hc : d - 1 < ((S.erase i).erase j).card := by
          have h₁ := loss S i
          have h₂ := loss (S.erase i) j
          omega
        rw [(cap_iff q _).mp hcap _ hc]
        ring

end AntipodalTrade
```
