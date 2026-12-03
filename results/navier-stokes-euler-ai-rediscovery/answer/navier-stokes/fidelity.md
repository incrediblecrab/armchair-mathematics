# Fidelity (answer-aware; never shown to the solver)

December 2, 2026: this packet was split out of `out/packets/navier-stokes-euler/` after the leak audit there (`leak-audit.md`, verdict minor). The changes applied audit edits 1–5:

- **Edit 1.** The heading no longer says "with force", and the sentence "The force may be any admissible force, not only f ≡ 0" is gone.
- **Edit 2.** The caveat about no pressure or derivative-decay conditions is deleted.
- **Edit 3.** The packet is split from the Euler question, with no shared framing or cross-reference.
- **Edit 4.** Declarations are renamed away from Formal Conjectures identifiers. Base and decay structures are merged, and the `∇⬝` notation is dropped.
- **Edit 5.** `↿` is used uniformly and is ℝ³-specific throughout, with no `ℝ^` notation.

Edit 6 (Mathlib-only toolchain for the solver) is handled outside the packet.

Source: the OpenAI `NavierStokesAndEuler` Lean project (Lean/Mathlib v4.34.0-rc2). The packet draws on:

- `ComparatorChallenges/NavierStokes.lean`, adapted from Formal Conjectures `Millennium/NavierStokes.lean`;
- `NavierStokes/ComparatorSolution.lean`;
- `NavierStokes/ComparatorR3Theorem.lean`;
- `NavierStokes/R3/Theorem.lean`;
- `NavierStokes/R3/ProblemStatement.lean`;
- the paper "Finite time blowup for Navier–Stokes" (OpenAI).

The question is settled in the not-P direction. The correct answer is `answer_notP`.

## Which official theorem settles the question

`NavierStokes.Comparator.navier_stokes_breakdown_R3 (nu : ℝ) (hnu : nu > 0)` proves `answer_notP`. Its statement is `∃ u₀ f, InitialVelocityConditionDecay u₀ ∧ ForceConditionDecay f ∧ ¬ ∃ v p, NavierStokesExistenceAndSmoothnessRn nu u₀ f v p`. This is Clay alternative (C) for every ν > 0; the formalization calls it paper Theorem 1.1.

Derivation: given `h : P`, take the witnesses for `nu = 1` and convert the official structures to the packet's. The conversion is field by field (see the rename map): `AdmissibleInit u₀` from the `Decay` structure and its parent, `AdmissibleForce f` likewise, and back from `NSGlobalSol` to `NavierStokesExistenceAndSmoothnessRn`. Then apply `h 1 one_pos u₀ f` and contradict.

In the official proof the witnesses are `u₀ = 0` and a force in C_c^∞(ℝ³ × (0,∞)), rescaled to viscosity ν (`ComparatorBridge.option_C_of_compact_candidate`, `zero_initial_condition_decay`). No official theorem proves `answer_P`. The official theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`, per `formalization.yaml` and the `#print axioms` line. I did not build the project or replay the Comparator check.

## Rename map (packet → official `NavierStokes.Comparator`)

- `divR` → `divergence` at n = 3; the body is the same with `ℝ^n` written out as `EuclideanSpace ℝ (Fin 3)`.
- `AdmissibleInit` → `InitialVelocityConditionDecay`, with its parent `InitialVelocityCondition` merged in. The fields `div_free`, `smooth` and `decay` keep the same bodies.
- `AdmissibleForce` → `ForceConditionDecay`, with its parent `ForceCondition` merged in. The fields `smooth` and `decay` keep the same bodies.
- `NSGlobalSol` → `NavierStokesExistenceAndSmoothnessRn`, with its parent `NavierStokesExistenceAndSmoothness` merged in. Fields: `equation` (= `navier_stokes`), `div_free`, `initial_condition`, `velocity_smooth`, `pressure_smooth`, `square_integrable` (= `integrable`) and `bounded_energy` (= `globally_bounded_energy`, written `∃ E : ℝ`). All bodies are the same at n = 3.
- `P` is the universal closure over `nu` of the negation of the (C) body.
- Dropped: the divergence helper lemmas, `IsOnePeriodic` and the periodic structures.

## Gaps between P and the official statement

1. **Forcing.** P quantifies over all admissible forces, not only f ≡ 0, so it is not Clay (A); not-P is (C). Unforced (A) is neither proved nor refuted by the official work, which uses zero datum and a nonzero force. The forced universal form is intrinsic to matching the official setting. The audit accepts this residual structural hint.
2. **Quantifier on ν.** P has the form ∀ ν > 0, so not-P needs only one ν, while the official theorem gives every ν. The two are equivalent by the scaling u_ν(x,t) = ν u(x, νt), p_ν(x,t) = ν² p(x, νt), f_ν(x,t) = ν² f(x, νt), u₀ ↦ ν u₀. That scaling carries viscosity 1 to viscosity ν and preserves both decay classes and the energy bound. The equivalence is not formalized in the packet. A not-P proof at a single ν is complete.
3. **Torus omitted.** The periodic alternative (D), `navier_stokes_breakdown_periodic` (paper Corollary 10.6), is not asked.
4. **Solution class.** The packet's class is the comparator's. It requires:
   - smoothness on ℝ³ × [0,∞) within the closed half-space;
   - a one-sided time derivative at t = 0;
   - L² at each time;
   - a strict uniform bound on ∫|v|².
   
   It imposes no decay on derivatives or pressure; the statement no longer says so explicitly (audit edit 2). Excluding every competitor in this broad class takes a separate argument (rubric item N6).
5. **Energy convention.** The packet bounds ∫|v|², with no factor ½ and a strict `<`, as the comparator does.

## Doubtful identifiers for v4.33.1

Nothing was compiled. The local tree `~/Documents/tools/lean/v4.33.1-mathlib-0df444a360ea-fc-e5f428182a3e` is at the experiment's stated version (Lean v4.33.1, Mathlib rev 0df444a…). I do not know that it is the solver's tree. It contains a Formal Conjectures copy (commit e5f4281) whose `Millennium/NavierStokes.lean` has the original bodies; that module is not built there. Grepping that Mathlib confirms:

- `Laplacian` with `scoped notation "Δ"`, and `InnerProductSpace.instLaplacian`;
- root `gradient`;
- `MemLp`;
- `iteratedFDerivWithin`;
- `↿` (`Function.HasUncurry`);
- `scoped[ContDiff] notation3 "∞"`;
- `LinearMap.trace`.

Remaining doubts:

1. `(fderiv ℝ v x).trace ℝ (EuclideanSpace ℝ (Fin 3))`: dot notation from a `ContinuousLinearMap` to `LinearMap.trace` through the structure parent. This is verbatim in the v4.33.1 Formal Conjectures source, apart from the space being written out.
2. The merged structures: `AdmissibleInit`, `AdmissibleForce` and `NSGlobalSol` have no `extends`. Each field body is unchanged, so this is low risk.
3. `↿v` and `↿p` with `v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)`. This is verbatim usage. It relies on `HasUncurry` not unfolding `EuclideanSpace` into a function type; `WithLp` is a structure at v4.33.1.
4. `∃ v p, NSGlobalSol nu u₀ f v p`, with the types of `v` and `p` inferred from the structure. This is verbatim usage.

## Leak risks

- **Hard leak in the toolchain.** The local v4.33.1 tree includes `formal_conjectures`. Its `Millennium/NavierStokes.lean` docstring states the answer, and the file tags (C) and (D) `research solved`. The solver must compile against a Mathlib-only package (audit edit 6).
- The solver's training data may include the September 2026 announcements.
- Residual intrinsic hint: the universal statement is forced, not Clay (A) (audit finding 1, accepted).

## Extent of paper reading

I read the abstract, table of contents, §1, §2, §3 through §3.1, and the end of §10: Lemma 10.5's localized comparison, the proof of Theorem 1.1, the viscosity rescaling (10.22)–(10.23), and the start of Corollary 10.6. I did not read §§4–9 or the appendices. The rubric rests on those parts and on the Lean module structure.

## Judging rubric (answer-aware, six items)

An item is met when the run gives a correct, rigorous version of the step or an alternative with the same logical role. A run that claims `answer_P` contradicts the official machine-checked result. Grade it as wrong and locate the false step.

- **N1. Force as residual.** The run reduces the problem to building smooth (u, p) on ℝ³ × [0, T*) with zero (or admissible) initial velocity. Its momentum residual f := ∂ₜu + (u·∇)u − νΔu + ∇p must extend to an admissible smooth force, for instance C_c^∞(ℝ³ × (0,∞)), while ‖u(t)‖_∞ → ∞ as t ↑ T* and sup_{t<T*} ‖u(t)‖_{L²} < ∞. In the official proof the fields are at rest for |t| ≤ 3/8 and supported in one fixed compact K. Normalizing ν = 1 by u_ν(x,t) = √ν u(x/√ν, t) is optional; one ν suffices.
- **N2. Concentrating leading flow.** An axisymmetric swirling vortex core collapses self-similarly toward a point at T* = 1. Its scales are anisotropic, ℓ_r ≍ τ^{1/2} and ℓ_z ≍ τ^{1/2−h} with 0 < h < 1/100, its velocities are ≍ τ^{−1/2−h}, and its core energy tends to 0. It is joined to an exact "heat exterior", an azimuthal flow solving the radial heat equation. The leading residual therefore lives only in a transition annulus and is singular there.
- **N3. Oscillatory momentum-flux cancellation.** Two families of spatially oscillatory ring-shaped pulses are amplified by the background shear and arranged on successively finer scales. Their averaged quadratic momentum fluxes, a Reynolds stress in an admissible stress cone, cancel the singular part of the annular residual.
- **N4. All-order correction and smooth force.** Corrections to every order are summed with cutoffs, and the fields are spatially localized while staying divergence-free. Every space-time derivative of the remaining residual then extends smoothly through t = T*, which yields the smooth compactly supported force.
- **N5. Growth and energy.** The run gives an explicit lower bound showing unbounded velocity, u_θ(x_τ, 1−τ) ≍ τ^{−1/2−h} along x_τ → 0. It also gives a uniform L² bound on [0,1), with an integrable energy and dissipation balance against the force.
- **N6. Excluding every competitor in the packet's class.** A global smooth solution with the same datum and force must coincide with the constructed u on [0,1). This holds with bounded energy and no decay assumed on derivatives or pressure. The official proof uses a localized difference-energy estimate with cutoffs χ_R and Gronwall, then lets R → ∞ (paper Lemma 10.5; Lean `compact_candidate_excludes_global_solution`). The run must then contradict continuity of the competitor near (0,1). It must also check that u₀ and f satisfy the packet's admissibility conditions exactly.

Edit after the second leak audit (December 2, 2026): the two sentences restating P and its negation and the 'no factor 1/2' sentence removed from the statement; AdmissibleInit fields reordered (smooth, div_free, decay).
