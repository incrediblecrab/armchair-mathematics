```lean
namespace TwinFold

def glue {ι : Type*} (i j : ι) (f g : Cube ι → ℝ) (x : Cube ι) : ℝ :=
  if x j = x i then f x else g x

private theorem degree_test {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (d : ℕ) :
    fourierDegree f ≤ d ↔
      ∀ S : Finset ι, d < S.card → fourierCoeff f S = 0 := by
  classical
  constructor
  · intro h S hs
    by_contra hn
    have hc : S.card ≤ fourierDegree f :=
      Finset.le_sup (f := Finset.card)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    omega
  · intro h
    apply Finset.sup_le
    intro S hS
    by_contra! hs
    exact (Finset.mem_filter.mp hS).2 (h S hs)

/-- Inverse folding: the equal-bit parent supplies the distinguished singleton,
while the other singleton contributions are averaged. The compatibility test
only compares coefficients avoiding both bits, and only in the top two levels
once the parent degrees are capped. -/
theorem glue_exact {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (f g : Cube ι → ℝ)
    (hf : IsBoolean f) (hg : IsBoolean g)
    (freeF : ∀ (x : Cube ι) (b : Bool), f (Function.update x j b) = f x)
    (freeG : ∀ (x : Cube ι) (b : Bool), g (Function.update x j b) = g x)
    (d : ℕ) :
    let F := glue i j f g
    IsBoolean F ∧
    average F = (average f + average g) / 2 ∧
    singletonSum F =
      (singletonSum f + singletonSum g + fourierCoeff f {i} - fourierCoeff g {i}) / 2 ∧
    (fourierDegree F ≤ d ↔
      fourierDegree f ≤ d ∧ fourierDegree g ≤ d ∧
      ∀ R : Finset ι, i ∉ R → j ∉ R → d < R.card + 2 →
        fourierCoeff f R = fourierCoeff g R) := by
  classical
  let F := glue i j f g
  let T (R : Finset ι) := insert j (if i ∈ R then R.erase i else insert i R)
  have plus : (fun x => F (foldPoint i j false x)) = f := by
    funext x
    simp [F, glue, foldPoint, Function.update_of_ne hij, freeF]
  have minus : (fun x => F (foldPoint i j true x)) = g := by
    funext x
    cases hx : x i <;>
      simp [F, glue, foldPoint, Function.update_of_ne hij, hx, freeG]
  have addC {R : Finset ι} (hj : j ∉ R) :
      fourierCoeff f R = fourierCoeff F R + fourierCoeff F (T R) := by
    have h := fold_coeff_away F hij false hj
    rw [plus] at h
    simpa [sign, T] using h
  have subC {R : Finset ι} (hj : j ∉ R) :
      fourierCoeff g R = fourierCoeff F R - fourierCoeff F (T R) := by
    have h := fold_coeff_away F hij true hj
    rw [minus] at h
    simpa [sign, T, sub_eq_add_neg] using h
  have cardT (R : Finset ι) (hi : i ∉ R) (hj : j ∉ R) :
      (T R).card = R.card + 2 := by
    have hn : j ∉ insert i R := by simp [Ne.symm hij, hj]
    change (insert j (if i ∈ R then R.erase i else insert i R)).card = _
    rw [if_neg hi, Finset.card_insert_of_notMem hn, Finset.card_insert_of_notMem hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    by_cases h : x j = x i
    · simpa only [glue, if_pos h] using hf x
    · simpa only [glue, if_neg h] using hg x
  · have emptyC (k : Cube ι → ℝ) : fourierCoeff k ∅ = average k := by
      rw [coeffAvg (inferInstance : Fintype (Cube ι))]
      simp [character]
    have a := addC (R := ∅) (by simp)
    have b := subC (R := ∅) (by simp)
    rw [emptyC f, emptyC F] at a
    rw [emptyC g, emptyC F] at b
    change average F = _
    linarith only [a, b]
  · have a := fold_singletonSum F hij false
    have b := fold_singletonSum F hij true
    rw [plus] at a
    rw [minus] at b
    simp [sign] at a b
    have hj : j ∉ ({i} : Finset ι) := by simp [Ne.symm hij]
    have u := addC hj
    have v := subC hj
    have ht : T {i} = {j} := by simp [T]
    rw [ht] at u v
    change singletonSum F = _
    linarith only [a, b, u, v]
  · change fourierDegree F ≤ d ↔ _
    constructor
    · intro hd
      have hp := fold_degree F hij false
      have hm := fold_degree F hij true
      rw [plus] at hp
      rw [minus] at hm
      refine ⟨hp.trans hd, hm.trans hd, ?_⟩
      intro R hi hj hbig
      have hz := (degree_test F d).mp hd (T R) (by rwa [cardT R hi hj])
      linarith only [addC hj, subC hj, hz]
    · rintro ⟨hdf, hdg, matchC⟩
      have zf := (degree_test f d).mp hdf
      have zg := (degree_test g d).mp hdg
      apply (degree_test F d).mpr
      intro S hbig
      by_cases hj : j ∈ S
      · by_cases hi : i ∈ S
        · let R := (S.erase j).erase i
          have hri : i ∉ R := Finset.notMem_erase _ _
          have hrj : j ∉ R := fun h =>
            (Finset.notMem_erase j S) (Finset.mem_of_mem_erase h)
          have him : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
          have hins : insert i R = S.erase j := Finset.insert_erase him
          have ht : T R = S := by
            change insert j (if i ∈ R then R.erase i else insert i R) = S
            rw [if_neg hri, hins, Finset.insert_erase hj]
          have he := matchC R hri hrj (by rwa [← cardT R hri hrj, ht])
          have a := addC hrj
          have b := subC hrj
          rw [ht] at a b
          linarith only [a, b, he]
        · let R := insert i (S.erase j)
          have hie : i ∉ S.erase j := fun h => hi (Finset.mem_of_mem_erase h)
          have hrj : j ∉ R := by simp [R, Ne.symm hij]
          have ht : T R = S := by
            simp [T, R, hie, Finset.insert_erase hj]
          have hc : R.card = S.card := by
            change (insert i (S.erase j)).card = _
            rw [Finset.card_insert_of_notMem hie, Finset.card_erase_add_one hj]
          have hr : d < R.card := by rwa [hc]
          have a := addC hrj
          have b := subC hrj
          rw [ht] at a b
          linarith only [a, b, zf R hr, zg R hr]
      · linarith only [addC hj, subC hj, zf S hbig, zg S hbig]

end TwinFold
```
