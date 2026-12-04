```lean
namespace PrefixTransport
noncomputable section

def avg (s : List Bool → ℝ) : ℕ → List Bool → ℝ
  | 0, u => s u
  | n+1, u => (avg s n (true :: u) + avg s n (false :: u)) / 2

def splitFlux (s : List Bool → ℝ) (n : ℕ) (u : List Bool) : ℝ :=
  (avg s n (true :: u) - avg s n (false :: u)) / 2

def work (s : List Bool → ℝ) : List ℝ → List Bool → ℝ
  | [], _ => 0
  | c :: cs, u =>
    c * |splitFlux s cs.length u| +
      (work s cs (true :: u) + work s cs (false :: u)) / 2

def rad : List ℝ → ℝ → ℝ
  | [], t => |t|
  | c :: cs, t => (rad cs (t+c) + rad cs (t-c)) / 2

-- Exactly the single-bit edge tests, with previously chosen bits fixed in u.
def edgeTests (g : List Bool → ℝ) : List ℝ → List Bool → Prop
  | [], _ => True
  | c :: cs, u =>
    (∀ w : List Bool, w.length = cs.length →
      |g (w ++ (true :: u)) - g (w ++ (false :: u))| ≤ c) ∧
    edgeTests g cs (true :: u) ∧ edgeTests g cs (false :: u)

theorem node_divergence (s : List Bool → ℝ) (u : List Bool) (n : ℕ) :
    avg s n (true :: u) - avg s (n+1) u = splitFlux s n u ∧
    avg s n (false :: u) - avg s (n+1) u = -splitFlux s n u := by
  constructor <;> simp only [avg, splitFlux] <;> ring

theorem avg_diff (g : List Bool → ℝ) (n : ℕ) (u v : List Bool) (c : ℝ)
    (h : ∀ w : List Bool, w.length = n → |g (w ++ u) - g (w ++ v)| ≤ c) :
    |avg g n u - avg g n v| ≤ c := by
  induction n generalizing u v with
  | zero => simpa [avg] using h [] rfl
  | succ n ih =>
    have child (b : Bool) : |avg g n (b :: u) - avg g n (b :: v)| ≤ c := by
      apply ih
      intro w hw
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        h (w ++ [b]) (by simp [hw])
    obtain ⟨A,B⟩ := abs_le.mp (child true)
    obtain ⟨C,D⟩ := abs_le.mp (child false)
    simp only [avg]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem flow_dual (s g : List Bool → ℝ) (cs : List ℝ) (u : List Bool)
    (hg : edgeTests g cs u) :
    2 * (avg (fun z => s z * g z) cs.length u -
      avg s cs.length u * avg g cs.length u) ≤ work s cs u := by
  induction cs generalizing u with
  | nil => simp [avg, work]
  | cons c cs ih =>
    obtain ⟨hedge, h₁, h₂⟩ := hg
    have H := avg_diff g cs.length (true :: u) (false :: u) c hedge
    let a := splitFlux s cs.length u
    let d := avg g cs.length (true :: u) - avg g cs.length (false :: u)
    have cross : a * d ≤ c * |a| := calc
      a * d ≤ |a * d| := le_abs_self _
      _ = |d| * |a| := by rw [abs_mul, mul_comm]
      _ ≤ c * |a| := mul_le_mul_of_nonneg_right H (abs_nonneg _)
    dsimp only [a, d, splitFlux] at cross
    simp only [List.length_cons, avg, work, splitFlux]
    linarith only [ih (true :: u) h₁, ih (false :: u) h₂, cross]

theorem all_sign_work (cs : List ℝ) (s : List Bool → ℝ) (hs : ∀ u, |s u| ≤ 1)
    (u : List Bool) (t : ℝ) :
    work s cs u + t * avg s cs.length u ≤ rad cs t := by
  induction cs generalizing u t with
  | nil =>
    simp only [work, List.length_nil, avg, rad, zero_add]
    calc
      t * s u ≤ |t * s u| := le_abs_self _
      _ = |t| * |s u| := abs_mul ..
      _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left (hs u) (abs_nonneg t)
      _ = _ := mul_one _
  | cons c cs ih =>
    simp only [work, List.length_cons, avg, rad, splitFlux]
    by_cases h : 0 ≤ (avg s cs.length (true :: u) - avg s cs.length (false :: u)) / 2
    · rw [abs_of_nonneg h]
      linarith only [ih (true :: u) (t+c), ih (false :: u) (t-c)]
    · rw [abs_of_nonpos (le_of_not_ge h)]
      linarith only [ih (true :: u) (t-c), ih (false :: u) (t+c)]

theorem rad_second_moment (cs : List ℝ) (t : ℝ) :
    (rad cs t)^2 ≤ t^2 + (cs.map (fun x => x^2)).sum := by
  induction cs generalizing t with
  | nil => simp [rad]
  | cons c cs ih =>
    simp only [rad, List.map_cons, List.sum_cons]
    nlinarith only [ih (t+c), ih (t-c), sq_nonneg (rad cs (t+c) - rad cs (t-c))]

theorem balanced_dual (cs : List ℝ) (s g : List Bool → ℝ) (u : List Bool)
    (hs : ∀ z, |s z| ≤ 1) (hzero : avg s cs.length u = 0)
    (hg : edgeTests g cs u) :
    2 * avg (fun z => s z * g z) cs.length u ≤
      Real.sqrt ((cs.map (fun x => x^2)).sum) := by
  have H := flow_dual s g cs u hg
  rw [hzero, zero_mul, sub_zero] at H
  have W := all_sign_work cs s hs u 0
  rw [zero_mul, add_zero] at W
  have R := rad_second_moment cs 0
  simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at R
  exact (H.trans W).trans ((le_abs_self _).trans (by
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt R))

end
end PrefixTransport
```
