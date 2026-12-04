```lean
namespace PrefixTransport

-- A word is stored in reverse order, so its next bit is prepended.
def avg (s : List Bool → ℝ) : ℕ → List Bool → ℝ
  | 0, u => s u
  | n+1, u => (avg s n (true :: u) + avg s n (false :: u)) / 2

def splitFlux (s : List Bool → ℝ) (n : ℕ) (u : List Bool) : ℝ :=
  (avg s n (true :: u) - avg s n (false :: u)) / 2

-- c is the squared Hilbert edge length, i.e. the weighted Hamming edge cost.
noncomputable def work (s : List Bool → ℝ) : List ℝ → List Bool → ℝ
  | [], _ => 0
  | c :: cs, u =>
    c * |splitFlux s cs.length u| +
      (work s cs (true :: u) + work s cs (false :: u)) / 2

noncomputable def rad : List ℝ → ℝ → ℝ
  | [], t => |t|
  | c :: cs, t => (rad cs (t+c) + rad cs (t-c)) / 2

theorem node_divergence (s : List Bool → ℝ) (u : List Bool) (n : ℕ) :
    avg s n (true :: u) - avg s (n+1) u = splitFlux s n u ∧
    avg s n (false :: u) - avg s (n+1) u = -splitFlux s n u := by
  constructor <;> simp only [avg, splitFlux] <;> ring

-- Bellman certificate for every source/sink labeling simultaneously.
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

end PrefixTransport
```
