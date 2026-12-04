```lean
namespace AffineLineCert

abbrev Entry := ℕ × ℕ

def budget (cap last room key : ℕ) : ℕ :=
  if key < last then 0 else if key = last then room else cap

private theorem budget_self (cap j room : ℕ) : budget cap j room j = room := by
  simp [budget]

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
      rw [budget_self] at hr
      have hh : w + charge xs j ≤ budget cap last room j := by omega
      simpa using hh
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

private def w19 : List ℕ :=
  [0,0,0,0,0,0,262,8873,5865,0,1309,0,3043,3522,0,1584,667,2585,4582,0,
   681,0,2501,5916,1874,4028,2354,248,989,5643,1586,911,3127,4898,1596,1610,
   6417,0,390,0,7677,1360,0,0,0,394,4261,0,2349,0,0,1400,3774,3576,5083,
   1415,1795,2987,2939,2820,2785,3903,2564,862,3895,2814,1860,0,2543,4112,
   2205,0,3791,3396,4044,2207,1041,2177,4318,1057,1468,4230,2801,0,902,
   3496,3437,2146,4980,1770,340,2463,161,0]

private def w20a : List ℕ :=
  [2494,5293,1462,0,0,0,0,2434,3317,0,0,6256,120,0,0,0,0,0,2763,569,0,0,
   0,529,3222,4557,1867,6488,0,1229,2043,3258,5651,2818,945,4421,4294,2358,
   3505,5240,2767,0,1459,0,0,0,0,0,0,412,3385,3095,3705,0,0,0,2199,4968,
   3658,4055,837,4347,2983,2859,3120,1709,1801,4820,1704,2328,3694,1050,
   507,4007,0,0,5721,4512,1491,983,4585,4746,963,4572,1958,2761,4384,1515,
   1718,1397,29,1643,0,2895,1919,0,4604,0,1114,3108,2321,2294,0,4913,1135,
   1416,0,0]

private def w20b : List ℕ :=
  [1554520,1104002,0,0,0,0,0,939467,569334,832677,0,2289158,836029,0,0,0,
   131144,0,636393,3273,0,373033,726208,138921,433757,1055461,350148,2172886,
   646560,302716,61756,1127413,1862431,626091,148076,875709,1791884,284314,
   1742185,1984528,1080759,858327,435043,0,0,0,0,0,313872,186905,1147019,
   559866,1006359,0,0,0,0,1104534,1385282,1674154,0,1597378,1040182,1024658,
   1082031,511502,862069,1289562,678875,572115,1110617,1045969,399596,827913,
   0,417667,1394632,1475394,1049637,0,1325342,1034502,121832,1470060,709725,
   873182,1430078,443234,594768,578496,364813,1107579,0,1129033,642851,0,
   1507737,78634,223268,1481489,630466,946513,0,1218886,554496,1126251,355510,0]

private def w21 : List ℕ :=
  [0,0,0,12,0,0,0,0,837,650,0,160,0,337,102,0,201,136,137,335,183,0,0,27,
   232,307,463,274,198,0,384,0,159,305,252,101,166,91,156,573,0,860,294,
   24,0,384,0,0,686,487,0,0,0,0,0,76,92,0,0,0,0,0,292,502,439,0,234,270,
   408,146,105,0,318,365,243,477,423,286,203,0,480,363,0,175,328,174,120,
   340,463,71,292,382,245,93,586,298,278,66,0,226,247,133,91,151,198,0,
   597,0,316,345,0,217,206,0,60,429,259,0,98,0]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checked19 : check 19 30002 21001 12001 3299988 w19 = true := by decide
private theorem checked20a : check 20 30003 19414 12354 3608328 w20a = true := by decide
private theorem checked20b :
    check 20 10000002 7073172 3902440 1209523908 w20b = true := by decide
private theorem checked21 : check 21 3002 2101 1201 396036 w21 = true := by decide

private theorem priceSum (L : Finset Line) (e m f : ℕ) :
    (∑ l ∈ L, capFor e m f l.1) =
      e * (∑ l ∈ L, capFor 1 0 0 l.1) + m * (∑ l ∈ L, capFor 0 1 0 l.1) +
        f * (∑ l ∈ L, capFor 0 0 1 l.1) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : l.1.val < 6 <;> by_cases k : l.1.val < 9 <;> simp [capFor,h,k]

private theorem integer_cut (N e m f : ℕ)
    (H :
      (N = 19 ∧ 3299988 ≤ 30002*e + 21001*m + 12001*f) ∨
      (N = 20 ∧ 3608328 ≤ 30003*e + 19414*m + 12354*f ∧
        1209523908 ≤ 10000002*e + 7073172*m + 3902440*f) ∨
      (N = 21 ∧ 396036 ≤ 3002*e + 2101*m + 1201*f)) :
    10 * ((N+2)^2 / 4) ≤ 10*e + 7*m + 4*f := by
  rcases H with ⟨rfl,h⟩ | ⟨rfl,h₁,h₂⟩ | ⟨rfl,h⟩
  · norm_num
    omega
  · norm_num
    by_contra! h
    have hm : m ≤ 13 := by omega
    have hf : f ≤ 5 := by omega
    interval_cases m <;> interval_cases f <;> omega
  · norm_num
    omega

theorem lattice22_lines (N : ℕ) (hN : N = 19 ∨ N = 20 ∨ N = 21)
    (L : Finset Line) (h : ∀ p : Point, p.length = 4 → p.sum = N →
      ∃ l ∈ L, chart N l.1 p = l.2) :
    10 * ((N+2)^2 / 4) ≤ ∑ l ∈ L, capFor 10 7 4 l.1 := by
  have aux (e m f t : ℕ) (w : List ℕ) (hh : check N e m f t w = true) :
      t ≤ e * (∑ l ∈ L, capFor 1 0 0 l.1) + m * (∑ l ∈ L, capFor 0 1 0 l.1) +
        f * (∑ l ∈ L, capFor 0 0 1 l.1) := by
    rw [← priceSum]
    exact certified_cut N e m f t w hh L h
  rw [priceSum]
  apply integer_cut
  rcases hN with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, aux _ _ _ _ _ checked19⟩
  · exact Or.inr (Or.inl ⟨rfl, aux _ _ _ _ _ checked20a, aux _ _ _ _ _ checked20b⟩)
  · exact Or.inr (Or.inr ⟨rfl, aux _ _ _ _ _ checked21⟩)

end AffineLineCert
```
