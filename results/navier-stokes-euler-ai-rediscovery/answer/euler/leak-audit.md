# Leak audit: Euler on ℝ³ packet

**Summary:** Nothing the solver sees indicates the answer direction, the method (wave packets, odd symmetry, compact support, finite lifespan, BKM), or key constants. What remains are provenance fingerprints. They could help a solver recognize the packet as a copy of a specific known formalization. On their own they are weak. They become stronger if the solver's training data includes the September 2026 announcements, which the notes already list as a risk.

## Findings

### 1. Field names and bodies kept verbatim from the official `Euler.lean` (provenance; weak to moderate)

- These field names are unchanged from the official file: `div_free`, `initial_condition`, `velocity_smooth`, `pressure_smooth`.
- This `decay` body is a token-for-token copy of the Formal Conjectures / comparator text: `∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K`.
- The declarations were renamed in edit 4, but the field layer and the decay body still match the source exactly.
- **What it could reveal:** item (4). The packet is the Formal Conjectures Millennium formalization with ν = 0, specifically the OpenAI comparator challenge. A solver that has seen that challenge, or news of its resolution, could recall the answer from it.
- **Strength:** weak against a solver with a pre-2026 cutoff, since the Formal Conjectures version is an open-conjecture `sorry` and carries no direction. Moderate against a solver whose training data includes the announcement.

### 2. Field order in the Lean file differs from the order in the text (provenance; weak)

- STATEMENT lists the admissibility conditions as: smooth, then div-free, then decay.
- `AdmissibleInit` lists them as: `div_free`, then `smooth`, then `decay`. This is the order inherited from the source structure (`div_free` came from the parent, the others from the child).
- **What it could reveal:** that the file was adapted from an existing formalization rather than written fresh. It adds to finding 1.

### 3. `open ... InnerProductSpace` is unused (provenance; very weak)

- `gradient` is a root-level declaration, and nothing else in the file uses the `InnerProductSpace` namespace.
- **What it could reveal:** an inherited header, which again points to the source file.

### 4. "without external force" (framing; very weak)

- Edit 3 removed the "ν = 0, f ≡ 0" cross-reference. This phrase still implies a forced sibling problem, which is how Fefferman's Navier–Stokes statement is framed.
- **What it could reveal:** that the packet came from a Millennium-style Navier–Stokes/Euler pair. It says nothing about the answer.
- It is also accurate and useful information about the equation. Removing it is optional.

### 5. "In item 6 there is no factor 1/2, and the inequality is strict." (emphasis; negligible)

- This matches Fefferman's own convention (`∫|u|² < C`), so it reads as an ordinary clarification.
- A strict versus non-strict bound does not affect either direction. **No leak.**

### 6. The negation is spelled out ("there is an admissible u₀ for which no global smooth solution exists") (framing; negligible)

- P is stated first, and `answer_P` precedes `answer_notP`. That is the neutral, conventional order.
- The spelled-out negation is symmetric boilerplate. **No leak.**

### 7. Background choices (no leak)

- **ℝ³ only, no periodic case:** ℝ³ is the default setting, so this is neutral.
- **Schwartz-type data class:** compact support, oddness and symmetry are all absent, so the witness shape is not hinted.
- **Solution class without pressure or derivative decay:** the class is not described anywhere as weak or nonstandard, so it does not hint at the competitor-exclusion issue (E6).
- **Settledness:** the "prove P or prove not-P" format with two `sorry` stubs is inherent to the task format and implies nothing beyond it.
- **No version information:** no Mathlib version, dates or authorship appear. The `MemLp` naming dates the Mathlib only roughly (2025 or later), which is harmless.

## VERDICT: minor

## Minimal edits

1. Rename the remaining inherited fields in `EulerGlobalSol`, for example:
   - `div_free` → `incompressible`
   - `initial_condition` → `init`
   - `velocity_smooth` → `v_smooth`
   - `pressure_smooth` → `p_smooth`

   In `AdmissibleInit`, rename `div_free` → `solenoidal`, `smooth` → `cinf` and `decay` → `rapid_decay`. Field bodies stay unchanged, so this does not affect fidelity.
2. Reorder `AdmissibleInit` to `smooth`, `div_free`, `decay`, so it matches the STATEMENT's order.
3. Change `open ContDiff Set InnerProductSpace MeasureTheory` to `open ContDiff Set MeasureTheory`. Check that it still elaborates; if `gradient` fails to resolve, revert.
4. *(Optional, moderate fidelity risk.)* Rewrite the decay bound so it is no longer verbatim, e.g. `‖iteratedFDeriv ℝ m u₀ x‖ * (1 + ‖x‖) ^ K ≤ C`. This is equivalent because `1 + ‖x‖ ≥ 1 > 0`, so `rpow` is positive. Update the rename map's "same bodies" claim and the derivation of `answer_notP` from `euler_breakdown_R3` accordingly. Skip this edit if the packet cannot be recompiled.
5. *(Optional.)* Replace "without external force" with "(unforced)" or drop it. The equation in item 1 already shows there is no forcing term.

No edits are needed for findings 5–7.
