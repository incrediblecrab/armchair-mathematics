import Mathlib

/-!
# The two-agent model of Luan, Li and Bei (arXiv:2612.18418v1, Section 2)

Two agents (`Bool`) and `m` goods (`Fin m`) with nonnegative additive valuations `V i g`. `d g = true` means good `g` is converted; a converted good is divisible and worth `α * V i g` to agent `i`, split as `share p true g = p g` to agent `true` and `share p false g = 1 - p g` to agent `false`; an unconverted good goes whole to agent `o g`. `bundleVal α V d o p i j` is agent `i`'s value of agent `j`'s bundle, and `EF` is the paper's Definition 1 (weak inequality). The number of conversions is `(Finset.univ.filter (fun g => d g = true)).card`.
-/

open Finset

namespace ConvertibleGoods

def share {m : ℕ} (p : Fin m → ℝ) (j : Bool) (g : Fin m) : ℝ := if j then p g else 1 - p g

def bundleVal {m : ℕ} (α : ℝ) (V : Bool → Fin m → ℝ) (d o : Fin m → Bool) (p : Fin m → ℝ) (i j : Bool) : ℝ :=
  ∑ g, if d g then α * V i g * share p j g else if o g = j then V i g else 0

def EF {m : ℕ} (α : ℝ) (V : Bool → Fin m → ℝ) (d o : Fin m → Bool) (p : Fin m → ℝ) : Prop :=
  ∀ i j : Bool, bundleVal α V d o p i j ≤ bundleVal α V d o p i i

end ConvertibleGoods
