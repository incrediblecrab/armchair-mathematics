import Mathlib

/-!
# The definitions of arXiv:2610.05832v1 and our universal reading of its open question

Agents are `[N] = {0, …, N − 1}` and levels `{0, …, K − 1}` (Section II-A). The complete conflict
graph `K_N` is fixed; a tie-breaking protocol is an orientation of its edges (Section II-B). The
conflict position is Eq. (5), the payoff `u_i(s) = f(pos_C(i, s))`, the game graph, flow and
gradient are those of Section II-C, flows carry the counting inner product (Section I-B), and
`ℰ_pot`, `ℰ_harm` and `ρ_pot` are Eqs. (8) and (9), with Mathlib's orthogonal projection onto
`im δ`. `UniversalCyclicExtension` is our universal reading of the question in Section VIII.
-/

namespace PriorityCoordination

open scoped InnerProductSpace RealInnerProductSpace

/-! ## Statement -/

/-- Profiles `s ∈ S := {0, …, K − 1}^N` (Section II-A); the agents are `[N] = {0, …, N − 1}`. -/
abbrev Profile (N K : ℕ) := Fin N → Fin K

/-- A deterministic tie-breaking protocol on the complete conflict graph `K_N` (Section II-B):
"we model a deterministic protocol as an orientation of the conflict edges: we write `j → i` if,
on a tie, `j` is served before `i`." Here `o.beats j i = true` is `j → i`; every pair of distinct
agents is oriented exactly one way. -/
structure Orientation (N : ℕ) where
  beats : Fin N → Fin N → Bool
  irrefl : ∀ i, beats i i = false
  orient : ∀ i j, i ≠ j → (beats i j = true ↔ beats j i = false)

/-- The orientation contains a directed cycle: some agent reaches itself along arrows `j → i`. -/
def Orientation.HasDirectedCycle {N : ℕ} (o : Orientation N) : Prop :=
  ∃ i, Relation.TransGen (fun j k => o.beats j k = true) i i

variable {N K : ℕ}

/-- The set counted in Eq. (5) on `C = K_N`, where `𝒩(i) = [N] ∖ {i}`:
`{j ∈ 𝒩(i) : s_j > s_i or (s_j = s_i, j → i)}`. -/
def servedBefore (o : Orientation N) (i : Fin N) (s : Profile N K) : Finset (Fin N) :=
  Finset.univ.filter fun j => j ≠ i ∧ (s i < s j ∨ (s j = s i ∧ o.beats j i = true))

theorem card_servedBefore_lt (o : Orientation N) (i : Fin N) (s : Profile N K) :
    (servedBefore o i s).card < N := by
  have h1 : servedBefore o i s ⊆ Finset.univ.erase i := by
    intro j hj
    simp only [servedBefore, Finset.mem_filter] at hj
    exact Finset.mem_erase.2 ⟨hj.2.1, Finset.mem_univ j⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h2
  have : 0 < N := Fin.pos i
  omega

/-- The conflict position `pos_C(i, s)` of Eq. (5), a rank in `{0, …, N − 1}`. -/
def pos (o : Orientation N) (i : Fin N) (s : Profile N K) : Fin N :=
  ⟨(servedBefore o i s).card, card_servedBefore_lt o i s⟩

/-- The payoff `u_i(s) = f(pos_C(i, s))` for a payoff-from-rank function `f` (Section II-B). -/
def payoff (o : Orientation N) (f : Fin N → ℝ) (i : Fin N) (s : Profile N K) : ℝ :=
  f (pos o i s)

/-- Edges of the game graph (Section II-C): "an edge `e = (i, s → s′)` for every agent `i`,
profile `s`, and level `s′_i > s_i` (with `s′_{−i} = s_{−i}`)", recorded as `(i, s, s′_i)`. -/
abbrev Edge (N K : ℕ) := {e : Fin N × Profile N K × Fin K // e.2.1 e.1 < e.2.2}

/-- The moving agent `i` of `e = (i, s → s′)`. -/
def Edge.agent (e : Edge N K) : Fin N := e.1.1
/-- The source profile `s` of `e = (i, s → s′)`. -/
def Edge.src (e : Edge N K) : Profile N K := e.1.2.1
/-- The target profile `s′ = (s′_i, s_{−i})` of `e = (i, s → s′)`. -/
def Edge.dst (e : Edge N K) : Profile N K := Function.update e.1.2.1 e.1.1 e.1.2.2

/-- Flows, functions on edges, with the counting inner product `⟨x, y⟩ = ∑_e x(e) y(e)`
(Section I-B). -/
abbrev Flow (N K : ℕ) := EuclideanSpace ℝ (Edge N K)

/-- The game's flow `u(i, s → s′) = u_i(s′) − u_i(s)` (Section II-C). -/
def gameFlow (o : Orientation N) (f : Fin N → ℝ) : Flow N K :=
  WithLp.toLp 2 fun e => payoff o f e.agent e.dst - payoff o f e.agent e.src

/-- The gradient `(δφ)(i, s → s′) = φ(s′) − φ(s)` (Section II-C). -/
def grad : (Profile N K → ℝ) →ₗ[ℝ] Flow N K where
  toFun φ := WithLp.toLp 2 fun e => φ e.dst - φ e.src
  map_add' φ ψ := by
    rw [← WithLp.toLp_add]
    congr 1
    funext e
    simp only [Pi.add_apply]
    ring
  map_smul' c φ := by
    rw [← WithLp.toLp_smul]
    congr 1
    funext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- `im δ`, the gradient flows. -/
abbrev gradients (N K : ℕ) : Submodule ℝ (Flow N K) := LinearMap.range (grad (N := N) (K := K))

/-- `δφ⋆`, "the projection of `u` onto `im δ`" in the Hodge decomposition `u = δφ⋆ + h` (Eq. (8)). -/
noncomputable def potPart (K : ℕ) (o : Orientation N) (f : Fin N → ℝ) : Flow N K :=
  (gradients N K).starProjection (gameFlow o f)

/-- `ℰ_pot := ‖δφ⋆‖²` (Eq. (9)). -/
noncomputable def Epot (K : ℕ) (o : Orientation N) (f : Fin N → ℝ) : ℝ := ‖potPart K o f‖ ^ 2

/-- `ℰ_harm := ‖h‖²` with `h = u − δφ⋆` (Eqs. (8) and (9)). -/
noncomputable def Eharm (K : ℕ) (o : Orientation N) (f : Fin N → ℝ) : ℝ :=
  ‖(gameFlow o f : Flow N K) - potPart K o f‖ ^ 2

/-- The potential share `ρ_pot := ℰ_pot / (ℰ_pot + ℰ_harm)` (Section II-C). -/
noncomputable def rhoPot (K : ℕ) (o : Orientation N) (f : Fin N → ℝ) : ℝ :=
  Epot K o f / (Epot K o f + Eharm K o f)

/-- `f` is nonconstant on the ranks `{0, …, N − 1}`. -/
def Nonconstant (f : Fin N → ℝ) : Prop := ∃ a b, f a ≠ f b

/-- `f` is affine on the ranks `{0, …, N − 1}`. -/
def IsAffine (f : Fin N → ℝ) : Prop := ∃ α β : ℝ, ∀ r : Fin N, f r = α + β * ((r : ℕ) : ℝ)

/-- Our universal reading of the question in Section VIII of arXiv:2610.05832v1, "whether
Theorem 2 extends to orientations with directed cycles": for every `N ≥ 3`, every `K ≥ 3` and
every orientation of `K_N` with a directed cycle, every nonconstant payoff-from-rank `f` has
`ρ_pot(f) ≤ (N − 1)/N`, with equality iff `f` is affine. -/
def UniversalCyclicExtension : Prop :=
  ∀ N K : ℕ, 3 ≤ N → 3 ≤ K → ∀ o : Orientation N, o.HasDirectedCycle →
    ∀ f : Fin N → ℝ, Nonconstant f →
      rhoPot K o f ≤ ((N : ℝ) - 1) / N ∧ (rhoPot K o f = ((N : ℝ) - 1) / N ↔ IsAffine f)

end PriorityCoordination
