```lean
namespace AffineLineCert

abbrev Entry := ℕ × ℕ

def budget (cap last room key : ℕ) : ℕ :=
  if key < last then 0 else if key = last then room else cap

def scan (cap : ℕ) : ℕ → ℕ → List Entry → Bool
  | _, _, [] => true
  | last, room, (j,w) :: xs =>
    decide (last ≤ j) && decide (w ≤ budget cap last room j) &&
      scan cap j (budget cap last room j - w) xs

def charge (xs : List Entry) (k : ℕ) : ℕ :=
  (xs.map fun p => if p.1 = k then p.2 else 0).sum

theorem scan_sound (cap k : ℕ) (xs : List Entry) (last room : ℕ)
    (h : scan cap last room xs = true) :
    charge xs k ≤ budget cap last room k := by
  induction xs generalizing last room with
  | nil => simp [charge]
  | cons p xs ih =>
    obtain ⟨j,w⟩ := p
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl,hw⟩,ht⟩ := h
    have hr := ih j (budget cap last room j - w) ht
    change (if j = k then w else 0) + charge xs k ≤ _
    by_cases hj : j = k
    · subst k
      simp only [if_pos rfl] 
      simp only [budget, lt_irrefl, if_false, if_pos rfl] at hr
      omega
    · simp only [if_neg hj, zero_add]
      rcases lt_or_gt_of_ne hj with hj' | hj'
      · have hk : last < k := lt_of_le_of_lt hl hj'
        simpa [budget, not_lt.mpr hj'.le, ne_of_gt hj', not_lt.mpr hk.le,
          ne_of_gt hk] using hr
      · simp only [budget, if_pos hj'] at hr
        omega

def checkColumn (cap : ℕ) (xs : List Entry) : Bool :=
  scan cap 0 cap (xs.mergeSort (fun a b => decide (a.1 ≤ b.1)))

theorem checkColumn_sound (cap : ℕ) (xs : List Entry)
    (h : checkColumn cap xs = true) (k : ℕ) : charge xs k ≤ cap := by
  let ys := xs.mergeSort (fun a b => decide (a.1 ≤ b.1))
  have hs : charge ys k ≤ budget cap 0 cap k := scan_sound cap k ys 0 cap h
  have hp : ys.Perm xs := List.mergeSort_perm _ _
  have he : charge ys k = charge xs k :=
    (hp.map (fun p : Entry => if p.1 = k then p.2 else 0)).sum_eq
  simpa [he, budget] using hs

theorem cover_sum {α β : Type*} (S : List (α × ℕ)) (L : Finset β)
    (hits : β → α → Prop) [DecidableRel hits]
    (h : ∀ p ∈ S, ∃ l ∈ L, hits l p.1) :
    (S.map Prod.snd).sum ≤ ∑ l ∈ L,
      (S.map fun p => if hits l p.1 then p.2 else 0).sum := by
  induction S with
  | nil => simp
  | cons p S ih =>
    obtain ⟨l,hl,hp⟩ := h p (by simp)
    have hsingle : p.2 ≤ ∑ j ∈ L, (if hits j p.1 then p.2 else 0) := by
      calc
        p.2 = (if hits l p.1 then p.2 else 0) := (if_pos hp).symm
        _ ≤ _ := Finset.single_le_sum (f := fun j => if hits j p.1 then p.2 else 0)
          (fun _ _ => Nat.zero_le _) hl
    have ht := ih (fun q hq => h q (by simp [hq]))
    simpa only [List.map_cons, List.sum_cons, Finset.sum_add_distrib] using
      Nat.add_le_add hsingle ht

abbrev Point := List ℕ
abbrev Line := Fin 13 × ℕ

def chart (N : ℕ) (i : Fin 13) (p : Point) : ℕ :=
  let a := p.getD 0 0
  let b := p.getD 1 0
  let c := p.getD 2 0
  let d := p.getD 3 0
  let enc := fun x y : ℕ => (2*N+1)*x+y
  match i.val with
  | 0 => enc c d
  | 1 => enc b d
  | 2 => enc b c
  | 3 => enc a d
  | 4 => enc a c
  | 5 => enc a b
  | 6 => enc (N+a-b) (N+c-d)
  | 7 => enc (N+a-c) (N+b-d)
  | 8 => enc (N+a-d) (N+b-c)
  | 9 => enc (N+b-d) (N+c-d)
  | 10 => enc (N+a-d) (N+c-d)
  | 11 => enc (N+a-d) (N+b-d)
  | _ => enc (N+a-c) (N+b-c)

def reps (N : ℕ) : List Point :=
  (List.range (N+1)).flatMap fun a =>
    (List.range (N-a+1)).flatMap fun b =>
      (List.range (N-a-b+1)).filterMap fun c =>
        let d := N-a-b-c
        if a ≤ b ∧ b ≤ c ∧ c ≤ d then some [a,b,c,d] else none

def sample (N : ℕ) (weights : List ℕ) : List (Point × ℕ) :=
  ((reps N).zip weights).flatMap fun (p,w) =>
    if w = 0 then [] else p.permutations.eraseDups.map fun q => (q,w)

def capFor (e m f : ℕ) (i : Fin 13) : ℕ :=
  if i.val < 6 then e else if i.val < 9 then m else f

def check (N e m f mass : ℕ) (weights : List ℕ) : Bool :=
  let S := sample N weights
  S.all (fun p => decide (p.1.length = 4 ∧ p.1.sum = N)) &&
    decide ((S.map Prod.snd).sum = mass) &&
    (List.finRange 13).all (fun i => checkColumn (capFor e m f i)
      (S.map fun p => (chart N i p.1,p.2)))

theorem certified_cut (N e m f mass : ℕ) (weights : List ℕ)
    (hc : check N e m f mass weights = true) (L : Finset Line)
    (h : ∀ p : Point, p.length = 4 → p.sum = N →
      ∃ l ∈ L, chart N l.1 p = l.2) :
    mass ≤ ∑ l ∈ L, capFor e m f l.1 := by
  let S := sample N weights
  change (S.all _ && decide ((S.map Prod.snd).sum = mass) &&
    (List.finRange 13).all _) = true at hc
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hs,hm⟩,hcols⟩ := hc
  rw [← hm]
  apply (cover_sum S L (fun l p => chart N l.1 p = l.2) ?_).trans
  · apply Finset.sum_le_sum
    intro l _
    have hc' := checkColumn_sound _ _ (hcols l.1 (by simp)) l.2
    simpa [charge, List.map_map, Function.comp_def] using hc'
  · intro p hp
    exact h p.1 (hs p hp).1 (hs p hp).2

end AffineLineCert
```
