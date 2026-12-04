```lean
namespace Shift13Cut

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Site := Fin 4 → ℕ
abbrev Dir := Fin 4 → ℤ
abbrev Row := ℕ × ℕ × ℕ × ℕ
abbrev Entry := Row × List ℕ

inductive Kind where
  | edge | mid | face
  deriving DecidableEq

def cost (r : Row) : Kind → ℕ
  | .edge => r.1
  | .mid => r.2.1
  | .face => r.2.2.1

def delta : Kind → Dir
  | .edge => ![0,0,1,-1]
  | .mid => ![1,1,-1,-1]
  | .face => ![-3,1,1,1]

def OnLine (d : Dir) (p q : Site) : Prop :=
  ∃ h : ℤ, ∀ j, (q j : ℤ) = (p j : ℤ) + h * d j

inductive Shape (n : ℕ) where
  | edge (a b : ℕ) (valid : a+b ≤ n)
  | mid (l b : ℕ) (valid : 2*l+b ≤ n)
  | face (c d : ℕ) (valid : c+d ≤ n)

def kind {n : ℕ} : Shape n → Kind
  | .edge .. => .edge
  | .mid .. => .mid
  | .face .. => .face

def length {n : ℕ} : Shape n → ℕ
  | .edge a b _ => n-a-b+1
  | .mid l _ _ => l+1
  | .face c d _ => (n-c-d)/3+1

def path {n : ℕ} (s : Shape n) (t : ℕ) : Site :=
  match s with
  | .edge a b _ => ![a,b,t,n-a-b-t]
  | .mid l b _ => ![t,t+b,l-t,l-t+(n-2*l-b)]
  | .face c d _ => ![n-c-d-3*t,t,t+c,t+d]

def points {n : ℕ} (s : Shape n) (σ : Equiv.Perm (Fin 4)) : Finset Site :=
  Finset.univ.image (fun t : Fin (length s) => path s t ∘ σ)

def ordered : Kind → Site → Prop
  | .edge, _ => True
  | .mid, p => p 0 ≤ p 1 ∧ p 2 ≤ p 3
  | .face, p => p 1 ≤ p 2 ∧ p 1 ≤ p 3

def tidy (k : Kind) (p : Site) : Equiv.Perm (Fin 4) :=
  match k with
  | .edge => Equiv.refl _
  | .mid =>
    (if p 0 ≤ p 1 then Equiv.refl _ else Equiv.swap 0 1).trans
      (if p 2 ≤ p 3 then Equiv.refl _ else Equiv.swap 2 3)
  | .face =>
    if p 1 ≤ p 2 ∧ p 1 ≤ p 3 then Equiv.refl _
    else if p 2 ≤ p 3 then Equiv.swap 1 2 else Equiv.swap 1 3

private theorem tidy_spec (k : Kind) (p : Site) :
    ordered k (p ∘ tidy k p) ∧ ∀ j, delta k (tidy k p j) = delta k j := by
  cases k with
  | edge => exact ⟨trivial, fun _ => rfl⟩
  | mid =>
    unfold tidy
    split_ifs <;> constructor
    all_goals first
      | intro j; fin_cases j <;> decide
      | norm_num [ordered, Function.comp_apply, Equiv.swap_apply_def] <;> omega
  | face =>
    unfold tidy
    split_ifs <;> constructor
    all_goals first
      | intro j; fin_cases j <;> decide
      | norm_num [ordered, Function.comp_apply, Equiv.swap_apply_def] <;> omega

private theorem canonical_line (n : ℕ) (k : Kind) (p : Site)
    (hn : p 0 + p 1 + p 2 + p 3 = n) (ho : ordered k p) :
    ∃ s : Shape n, kind s = k ∧
      ∀ q : Site, OnLine (delta k) p q → ∃ t : Fin (length s), path s t = q := by
  cases k with
  | edge =>
    let s : Shape n := .edge (p 0) (p 1) (by omega)
    refine ⟨s,rfl,?_⟩
    rintro q ⟨h,hh⟩
    have h₀ := hh 0
    have h₁ := hh 1
    have h₂ := hh 2
    have h₃ := hh 3
    simp [delta] at h₀ h₁ h₂ h₃
    refine ⟨⟨q 2, by dsimp [s,length]; omega⟩, ?_⟩
    funext j
    fin_cases j <;> simp [s,path] <;> omega
  | mid =>
    change p 0 ≤ p 1 ∧ p 2 ≤ p 3 at ho
    let s : Shape n := .mid (p 0 + p 2) (p 1 - p 0) (by omega)
    refine ⟨s,rfl,?_⟩
    rintro q ⟨h,hh⟩
    have h₀ := hh 0
    have h₁ := hh 1
    have h₂ := hh 2
    have h₃ := hh 3
    simp [delta] at h₀ h₁ h₂ h₃
    refine ⟨⟨q 0, by dsimp [s,length]; omega⟩, ?_⟩
    funext j
    fin_cases j <;> simp [s,path] <;> omega
  | face =>
    change p 1 ≤ p 2 ∧ p 1 ≤ p 3 at ho
    let s : Shape n := .face (p 2 - p 1) (p 3 - p 1) (by omega)
    refine ⟨s,rfl,?_⟩
    rintro q ⟨h,hh⟩
    have h₀ := hh 0
    have h₁ := hh 1
    have h₂ := hh 2
    have h₃ := hh 3
    simp [delta] at h₀ h₁ h₂ h₃
    refine ⟨⟨q 1, by dsimp [s,length]; omega⟩, ?_⟩
    funext j
    fin_cases j <;> simp [s,path] <;> omega

private theorem classify_line (n : ℕ) (k : Kind) (d : Dir) (p : Site)
    (hn : ∑ j, p j = n) (π : Equiv.Perm (Fin 4))
    (hd : ∀ j, d (π j) = delta k j) :
    ∃ (s : Shape n) (σ : Equiv.Perm (Fin 4)), kind s = k ∧
      ∀ q : Site, OnLine d p q → q ∈ points s σ := by
  classical
  let ρ := tidy k (p ∘ π)
  let τ := ρ.trans π
  obtain ⟨ho,hδ⟩ := tidy_spec k (p ∘ π)
  have he (j : Fin 4) : d (τ j) = delta k j := (hd (ρ j)).trans (hδ j)
  have hn' : (p ∘ τ) 0 + (p ∘ τ) 1 + (p ∘ τ) 2 + (p ∘ τ) 3 = n := by
    have h := (Equiv.sum_comp τ p).trans hn
    simpa [Function.comp_apply, Fin.sum_univ_succ, Nat.add_assoc] using h
  obtain ⟨s,hk,hs⟩ := canonical_line n k (p ∘ τ) hn' ho
  refine ⟨s,τ.symm,hk,?_⟩
  rintro q ⟨h,hl⟩
  obtain ⟨t,ht⟩ := hs (q ∘ τ) ⟨h, fun j => by
    simpa only [Function.comp_apply, he] using hl (τ j)⟩
  apply Finset.mem_image.mpr
  refine ⟨t, Finset.mem_univ _, ?_⟩
  funext j
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun ht (τ.symm j)

def sumLt : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => sumLt n f + f n

private theorem sumLt_fin (n : ℕ) (f : ℕ → ℕ) : sumLt n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [sumLt]
  | succ n ih =>
    rw [sumLt, ih, Fin.sum_univ_castSucc]
    rfl

def sorted4 (v : Site) : Site :=
  let p := min (v 0) (v 1)
  let q := max (v 0) (v 1)
  let r := min (v 2) (v 3)
  let s := max (v 2) (v 3)
  ![min p r, min (max p r) (min q s), max (max p r) (min q s), max q s]

private theorem sorted_le (v : Site) (i : Fin 4) (t : ℕ) :
    sorted4 v i ≤ t ↔ i.val < ∑ j : Fin 4, (if v j ≤ t then 1 else 0 : ℕ) := by
  let b : Fin 4 → ℕ := fun j => if v j ≤ t then 1 else 0
  have hs : ∑ j, b j = b 0 + (b 1 + (b 2 + b 3)) := by simp [Fin.sum_univ_succ]
  change sorted4 v i ≤ t ↔ i.val < ∑ j, b j
  rw [hs]
  clear hs
  by_cases h₀ : v 0 ≤ t <;> by_cases h₁ : v 1 ≤ t <;>
    by_cases h₂ : v 2 ≤ t <;> by_cases h₃ : v 3 ≤ t <;>
    fin_cases i <;> norm_num [b, sorted4, min_le_iff, max_le_iff, *]

private theorem sorted_perm (v : Site) (π : Equiv.Perm (Fin 4)) :
    sorted4 (v ∘ π) = sorted4 v := by
  funext i
  have he (t : ℕ) : sorted4 (v ∘ π) i ≤ t ↔ sorted4 v i ≤ t := by
    rw [sorted_le, sorted_le]
    let F : Fin 4 → ℕ := fun j => if v j ≤ t then 1 else 0
    change (i.val < ∑ j, F (π j)) ↔ i.val < ∑ j, F j
    rw [Equiv.sum_comp π F]
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

def rank (n a b c : ℕ) : ℕ :=
  let width := fun i j : ℕ => (n-i-j)/2 + 1 - j
  sumLt a (fun i => sumLt ((n-i)/3+1-i) (fun k => width i (i+k))) +
    sumLt (b-a) (fun k => width a (a+k)) + (c-b)

def weight (n : ℕ) (t : List ℕ) (x : Site) : ℕ :=
  t.getD (rank n (sorted4 x 0) (sorted4 x 1) (sorted4 x 2)) 0

def mass (n : ℕ) (w : Site → ℕ) : ℕ :=
  sumLt (n+1) fun a => sumLt (n-a+1) fun b => sumLt (n-a-b+1) fun c =>
    w ![a,b,c,n-a-b-c]

abbrev Index (n : ℕ) :=
  (a : Fin (n+1)) × (b : Fin (n-a.val+1)) × Fin (n-a.val-b.val+1)

def site {n : ℕ} (p : Index n) : Site :=
  ![p.1.val, p.2.1.val, p.2.2.val, n-p.1.val-p.2.1.val-p.2.2.val]

private theorem site_sum {n : ℕ} (p : Index n) : ∑ j, site p j = n := by
  rcases p with ⟨a,b,c⟩
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  simp [site, Fin.sum_univ_succ] <;> omega

private theorem site_injective (n : ℕ) : Function.Injective (@site n) := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  have ha : a = a' := Fin.ext (congrFun h 0)
  subst a'
  have hb : b = b' := Fin.ext (congrFun h 1)
  subst b'
  have hc : c = c' := Fin.ext (congrFun h 2)
  subst c'
  rfl

private theorem total_on_sites (n : ℕ) (w : Site → ℕ) :
    mass n w = ∑ x ∈ Finset.univ.image (@site n), w x := by
  classical
  rw [Finset.sum_image (fun _ _ _ _ h => site_injective n h)]
  simp only [mass, sumLt_fin, Fintype.sum_sigma]
  rfl

private theorem path_injective {n : ℕ} (s : Shape n) (σ : Equiv.Perm (Fin 4)) :
    Function.Injective (fun t : Fin (length s) => path s t ∘ σ) := by
  intro t u h
  have he (j : Fin 4) : path s t j = path s u j := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h (σ.symm j)
  cases s with
  | edge a b v => exact Fin.ext (he 2)
  | mid l b v => exact Fin.ext (he 0)
  | face c d v => exact Fin.ext (he 1)

private theorem row_on_line {n : ℕ} (s : Shape n) (σ : Equiv.Perm (Fin 4)) (t : List ℕ) :
    ∑ x ∈ points s σ, weight n t x = sumLt (length s) (fun j => weight n t (path s j)) := by
  classical
  rw [points, Finset.sum_image (fun _ _ _ _ h => path_injective s σ h), sumLt_fin]
  simp only [weight, sorted_perm]

private theorem covered_weight {X L : Type*} [Fintype L] (U : Finset X) (C : L → Finset X)
    (w : X → ℕ) (hc : ∀ x ∈ U, ∃ i, x ∈ C i) :
    ∑ x ∈ U, w x ≤ ∑ i, ∑ x ∈ C i, w x := by
  classical
  calc
    _ ≤ ∑ x ∈ U, ∑ i, if x ∈ C i then w x else 0 := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨i,hi⟩ := hc x hx
      exact (if_pos hi : (if x ∈ C i then w x else 0) = w x).symm.le.trans
        (Finset.single_le_sum (f := fun j => if x ∈ C j then w x else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    _ = ∑ i, ∑ x ∈ U, if x ∈ C i then w x else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset (fun x hx => (Finset.mem_filter.mp hx).2)

def verify (n : ℕ) (u : Entry) : Bool :=
  let w := weight n u.2
  decide (u.1.2.2.2 ≤ mass n w) &&
    ((List.range (n+1)).all fun a => (List.range (n-a+1)).all fun b =>
      decide (sumLt (n-a-b+1) (fun j => w ![a,b,j,n-a-b-j]) ≤ u.1.1)) &&
    ((List.range (n/2+1)).all fun l => (List.range (n-2*l+1)).all fun b =>
      decide (sumLt (l+1) (fun j => w ![j,j+b,l-j,l-j+(n-2*l-b)]) ≤ u.1.2.1)) &&
    ((List.range (n+1)).all fun c => (List.range (n-c+1)).all fun d =>
      decide (sumLt ((n-c-d)/3+1) (fun j => w ![n-c-d-3*j,j,j+c,j+d]) ≤ u.1.2.2.1))

private theorem verify_sound {n : ℕ} {u : Entry} (h : verify n u = true) :
    u.1.2.2.2 ≤ mass n (weight n u.2) ∧
    ∀ s : Shape n, sumLt (length s) (fun j => weight n u.2 (path s j)) ≤ cost u.1 (kind s) := by
  simp only [verify, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨ht,he⟩,hm⟩,hf⟩ := h
  refine ⟨ht, ?_⟩
  intro s
  cases s with
  | edge a b v => exact he a (by omega) b (by omega)
  | mid l b v => exact hm l (by omega) b (by omega)
  | face c d v => exact hf c (by omega) d (by omega)

def t19 : List ℕ :=
  [0,0,0,0,0,0,43,1478,977,0,218,0,507,586,0,263,111,430,763,0,113,0,416,
   985,312,671,392,41,164,940,264,151,521,816,265,268,1069,0,65,0,1279,226,0,
   0,0,65,710,0,391,0,0,233,629,595,847,235,299,497,489,470,464,650,427,143,
   649,469,309,0,423,685,367,0,631,565,673,367,173,362,719,176,244,704,466,0,
   150,582,572,357,830,294,56,410,26,0]

def t20a : List ℕ :=
  [12786,6986,0,0,1676,0,0,16781,6005,5762,0,26532,0,0,0,0,2404,4272,9804,
   0,0,4054,12049,1704,3690,11386,4495,25237,894,0,5692,12090,17558,9708,0,
   10954,16766,0,17106,22357,9290,0,5757,0,0,0,0,0,0,0,8097,10491,9758,0,0,0,
   4319,14215,14023,17441,606,19670,8309,9069,11296,2096,7834,14888,5446,2161,
   12116,8005,4720,10859,0,11692,8709,11882,10777,0,13874,11862,0,12754,2439,
   7196,15898,4882,6116,4687,1750,12705,109,13458,4892,2129,16155,0,1487,13705,
   10244,7407,0,13645,5451,11367,117,0]

def t20b : List ℕ :=
  [14134,29990,8285,0,0,0,0,13791,18797,0,0,35448,680,0,0,0,0,0,15659,3221,
   0,0,0,2996,18255,25822,10576,36766,0,6965,11578,18464,32022,15970,5354,
   25054,24332,13363,19860,29693,15677,0,8270,0,0,0,0,0,0,2334,19179,17538,
   20997,0,0,0,12462,28153,20726,22977,4745,24630,16904,16199,17677,9682,
   10206,27313,9658,13190,20933,5950,2872,22704,0,0,32421,25568,8448,5571,
   25979,26892,5456,25906,11096,15647,24840,8587,9734,7919,166,9312,0,16402,
   10871,0,26087,0,6312,17611,13152,12999,0,27841,6433,8023,0,0]

def t20c : List ℕ :=
  [63735,45264,0,0,0,0,0,38518,23342,34139,0,93855,34277,0,0,0,5376,0,26092,
   134,0,15294,29774,5695,17784,43273,14356,89088,26508,12411,2532,46223,76359,
   25669,6071,35904,73467,11656,71429,81365,44311,35191,17836,0,0,0,0,0,12868,
   7663,47027,22954,41260,0,0,0,0,45285,56796,68640,0,65492,42647,42010,44363,
   20971,35344,52872,27833,23456,45535,42884,16383,33944,0,17124,57179,60491,
   43035,0,54339,42414,4995,60272,29098,35800,58633,18172,24385,23718,14957,
   45410,0,46290,26356,0,61817,3223,9154,60741,25849,38807,0,49974,22734,
   46176,14575,0]

def t21 : List ℕ :=
  [0,0,0,20,0,0,0,0,1395,1084,0,265,0,562,170,0,334,226,229,559,305,0,0,45,
   386,511,771,455,330,0,640,0,264,508,419,167,277,151,259,954,0,1432,490,39,
   0,639,0,0,1143,811,0,0,0,0,0,125,153,0,0,0,0,0,487,835,730,0,389,449,679,
   243,175,0,529,609,404,795,705,476,338,0,800,604,0,290,547,290,199,567,771,
   117,487,637,408,154,976,496,462,109,0,376,412,222,151,251,330,0,994,0,526,
   574,0,361,344,0,99,715,431,0,162,0]

def entries (n : ℕ) : List Entry :=
  if n = 19 then [((4997,3497,1999,549336),t19)]
  else if n = 20 then [((99998,69998,39999,12086846),t20a),
    ((169998,109998,69999,20446566),t20b), ((409998,289999,159999,49589832),t20c)]
  else [((4998,3498,1999,659312),t21)]

def charge (q : Row) (e m f : ℕ) := q.1*e + q.2.1*m + q.2.2.1*f

def checkCut (T : ℕ) (rows : List Entry) : Bool :=
  (List.range ((T-1)/10+1)).all fun e =>
    (List.range ((T-1-10*e)/7+1)).all fun m =>
      rows.any fun u => decide (charge u.1 e m ((T-1-10*e-7*m)/4) < u.1.2.2.2)

def checkedLevel (n : ℕ) : Bool :=
  ((entries n).all (verify n)) && checkCut (110*(n-9)) (entries n)

private theorem checked : checkedLevel 19 = true ∧ checkedLevel 20 = true ∧
    checkedLevel 21 = true := by decide +kernel

private theorem checkCut_sound {T : ℕ} {rows : List Entry} (hc : checkCut T rows = true)
    (e m f : ℕ) (hr : ∀ u ∈ rows, u.1.2.2.2 ≤ charge u.1 e m f) :
    T ≤ 10*e+7*m+4*f := by
  by_contra! h
  simp only [checkCut, List.all_eq_true, List.mem_range, List.any_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨u,hu,hbad⟩ := hc e (by omega) m (by omega)
  have hf : f ≤ (T-1-10*e-7*m)/4 := by omega
  have hm := Nat.mul_le_mul_left u.1.2.2.1 hf
  have hle : charge u.1 e m f ≤ charge u.1 e m ((T-1-10*e-7*m)/4) :=
    Nat.add_le_add_left hm _
  exact (not_lt_of_ge ((hr u hu).trans hle)) hbad

def tally {L : Type*} [Fintype L] (k : L → Kind) (tag : Kind) : ℕ :=
  ∑ l, if k l = tag then 1 else 0

private theorem sum_cost {L : Type*} [Fintype L] (k : L → Kind) (q : Row) :
    ∑ l, cost q (k l) = charge q (tally k .edge) (tally k .mid) (tally k .face) := by
  classical
  unfold charge tally
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  cases h : k l <;> simp [cost,h]

theorem finite_cut {L : Type*} [Fintype L] (n : ℕ) (hn : n = 19 ∨ n = 20 ∨ n = 21)
    (k : L → Kind) (d : L → Dir) (p : L → Site) (π : L → Equiv.Perm (Fin 4))
    (hp : ∀ l, ∑ j, p l j = n) (hd : ∀ l j, d l (π l j) = delta (k l) j)
    (cover : ∀ x : Site, (∑ j, x j) = n → ∃ l, OnLine (d l) (p l) x) :
    110*(n-9) ≤ 10*tally k .edge + 7*tally k .mid + 4*tally k .face := by
  classical
  have hc : checkedLevel n = true := by
    rcases hn with rfl | rfl | rfl
    · exact checked.1
    · exact checked.2.1
    · exact checked.2.2
  simp only [checkedLevel, Bool.and_eq_true, List.all_eq_true] at hc
  choose s σ hs hline using fun l => classify_line n (k l) (d l) (p l) (hp l) (π l) (hd l)
  have coversites : ∀ x ∈ Finset.univ.image (@site n), ∃ l, x ∈ points (s l) (σ l) := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l,hl⟩ := cover _ (site_sum z)
    exact ⟨l,hline l _ hl⟩
  apply checkCut_sound hc.2
  intro u hu
  obtain ⟨hm,hcap⟩ := verify_sound (hc.1 u hu)
  rw [total_on_sites] at hm
  rw [← sum_cost]
  refine hm.trans ((covered_weight _ _ _ coversites).trans ?_)
  apply Finset.sum_le_sum
  intro l _
  rw [row_on_line, ← hs l]
  exact hcap (s l)

end Shift13Cut
```
