```lean
namespace Shift13Cert

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def sumLt : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => sumLt n f + f n

-- Lexicographic rank of a sorted quadruple with sum n; the fourth entry is forced.
def rank (n a b c : ℕ) : ℕ :=
  let width := fun i j : ℕ => (n-i-j)/2 + 1 - j
  sumLt a (fun i => sumLt ((n-i)/3+1-i) (fun k => width i (i+k))) +
    sumLt (b-a) (fun k => width a (a+k)) + (c-b)

abbrev Weight := ℕ → ℕ → ℕ → ℕ → ℕ

def weight (n : ℕ) (table : List ℕ) : Weight := fun a b c d =>
  let p := min a b
  let q := max a b
  let r := min c d
  let s := max c d
  let u := max p r
  let v := min q s
  table.getD (rank n (min p r) (min u v) (max u v)) 0

def mass (n : ℕ) (w : Weight) : ℕ :=
  sumLt (n+1) fun a => sumLt (n-a+1) fun b => sumLt (n-a-b+1) fun c =>
    w a b c (n-a-b-c)

def edge (n : ℕ) (w : Weight) (a b : ℕ) : ℕ :=
  sumLt (n-a-b+1) fun t => w a b t (n-a-b-t)

def mid (n : ℕ) (w : Weight) (l b : ℕ) : ℕ :=
  sumLt (l+1) fun t => w t (t+b) (l-t) (l-t+(n-2*l-b))

def face (n : ℕ) (w : Weight) (c d : ℕ) : ℕ :=
  let s := n-c-d
  sumLt (s/3+1) fun t => w (s-3*t) t (t+c) (t+d)

structure Bounds (n : ℕ) (w : Weight) (E M F W : ℕ) : Prop where
  total : W ≤ mass n w
  edges : ∀ a b, a+b ≤ n → edge n w a b ≤ E
  mids : ∀ l b, 2*l+b ≤ n → mid n w l b ≤ M
  faces : ∀ c d, c+d ≤ n → face n w c d ≤ F

def verify (n : ℕ) (t : List ℕ) (E M F W : ℕ) : Bool :=
  let w := weight n t
  decide (W ≤ mass n w) &&
    ((List.range (n+1)).all fun a => (List.range (n-a+1)).all fun b =>
      decide (edge n w a b ≤ E)) &&
    ((List.range (n/2+1)).all fun l => (List.range (n-2*l+1)).all fun b =>
      decide (mid n w l b ≤ M)) &&
    ((List.range (n+1)).all fun c => (List.range (n-c+1)).all fun d =>
      decide (face n w c d ≤ F))

theorem verify_sound {n E M F W : ℕ} {t : List ℕ}
    (h : verify n t E M F W = true) : Bounds n (weight n t) E M F W := by
  simp only [verify, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨ht,he⟩,hm⟩,hf⟩ := h
  exact ⟨ht, fun a b hab => he a (by omega) b (by omega),
    fun l b hlb => hm l (by omega) b (by omega),
    fun c d hcd => hf c (by omega) d (by omega)⟩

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

theorem packing_rows :
    Bounds 19 (weight 19 t19) 4997 3497 1999 549336 ∧
    Bounds 20 (weight 20 t20a) 99998 69998 39999 12086846 ∧
    Bounds 20 (weight 20 t20b) 169998 109998 69999 20446566 ∧
    Bounds 20 (weight 20 t20c) 409998 289999 159999 49589832 ∧
    Bounds 21 (weight 21 t21) 4998 3498 1999 659312 := by
  refine ⟨verify_sound ?_, verify_sound ?_, verify_sound ?_, verify_sound ?_, verify_sound ?_⟩
  all_goals decide +kernel

end Shift13Cert
```
