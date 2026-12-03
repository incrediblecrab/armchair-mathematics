# Fidelity (answer-aware; never shown to the solver)

December 2, 2026: this packet was split out of `out/packets/navier-stokes-euler/` after the leak audit there (`leak-audit.md`, verdict minor). It applies audit edits 1–5:

- **Edit 1.** The heading is neutral.
- **Edit 2.** The caveat about no pressure or derivative-decay conditions is deleted.
- **Edit 3.** The question is split from the Navier–Stokes one, with no shared framing and no "ν = 0, f ≡ 0" cross-reference.
- **Edit 4.** Declarations are renamed away from Formal Conjectures identifiers, the base and decay structures are merged, and the `∇⬝` notation is dropped.
- **Edit 5.** The velocity and pressure fields use `↿` instead of `Function.uncurry`, and the file is ℝ³-specific throughout with no `ℝ^` notation.

Edit 6 (a Mathlib-only toolchain for the solver) is handled outside the packet.

Sources, all from the OpenAI `NavierStokesAndEuler` Lean project (Lean/Mathlib v4.34.0-rc2) unless noted:

- `ComparatorChallenges/Euler.lean`, adapted from Formal Conjectures `Millennium/NavierStokes.lean`;
- `Euler/Solution.lean`;
- the paper "Finite time blowup for the Euler equation" (OpenAI).

The question is settled in the not-P direction. The correct answer is `answer_notP`.

## Which official theorem settles the question

`Euler.euler_breakdown_R3 : ∃ u₀, InitialVelocityConditionDecay u₀ ∧ ¬ ∃ v p, EulerExistenceAndSmoothnessR3 u₀ v p` is `¬ P` after the rename map, so it proves `answer_notP`. Deriving it means converting the official structures to the packet's field by field. `↿v` and `Function.uncurry v` are the same function.

`Euler.exists_compact_smooth_euler_singularity` strengthens the result. The same datum is compactly supported and nonzero, and it has a finite maximal lifespan T* ∈ (0,1] in an all-order Sobolev class. Along that solution the C¹ norm has limsup ∞ and ∫₀^{T*} ‖ω‖_∞ = ∞. Its last conjunct is again non-existence in the global class.

No official theorem proves `answer_P`. Both official theorems use only `propext`, `Classical.choice` and `Quot.sound`, according to `formalization.yaml`; I did not build the project or replay the Comparator check.

## Rename map (packet → official `Euler`)

- `divR` → `Euler.divergence`. The body is the same.
- `AdmissibleInit` → `Euler.InitialVelocityConditionDecay` with its parent `Euler.InitialVelocityCondition` merged in. The fields `div_free`, `smooth` and `decay` keep the same bodies.
- `EulerGlobalSol` → `Euler.EulerExistenceAndSmoothnessR3` with its parent `Euler.EulerExistenceAndSmoothness` merged in. The field correspondences are:
  - `equation` = `euler`;
  - `div_free`, `initial_condition`, `velocity_smooth` and `pressure_smooth` keep their names; the two smoothness fields now use `↿` in place of `Function.uncurry`;
  - `square_integrable` = `integrable`;
  - `bounded_energy` = `globally_bounded_energy`.
- `P` is the negation of the `euler_breakdown_R3` body.
- Dropped: the finite-lifespan block of `Euler.lean` (`toL2`, `SobolevSmoothOn`, `EulerSobolevExistenceAndSmoothnessR3On`, `vorticity`, `velocityC1Norm`, `vorticityNorm`). Those definitions would reveal the answer.

## Gaps between P and the official statement

1. **Data class.** P ranges over the Schwartz-type decay class, exactly as `euler_breakdown_R3` does. The paper states its theorem for C_c^∞ divergence-free data. `exists_compact_smooth_euler_singularity` shows that not-P holds even when the data are restricted to compact support. A not-P proof with any admissible datum is correct.
2. **Solution class.** The packet's class is the comparator's:
   - smoothness on ℝ³ × [0,∞) within the closed half-space;
   - a one-sided time derivative at t = 0;
   - L² at each time;
   - a strict uniform bound on ∫|v|².
   
   It imposes no decay on derivatives or pressure; the statement no longer says so explicitly (audit edit 2). The paper's maximal-lifespan statement lives in a Sobolev class, so excluding every competitor in the comparator class takes a separate argument (rubric item E6).
3. **Energy convention.** The bound is on ∫|v|² with no factor ½ and a strict `<`, as in the comparator.

## Doubtful identifiers for v4.33.1

Nothing was compiled. I grepped a local tree at the stated version, `~/Documents/tools/lean/v4.33.1-mathlib-0df444a360ea-fc-e5f428182a3e`; I do not know whether it is the solver's tree. In its Mathlib I confirmed:

- root `gradient`;
- `MemLp`;
- `↿` (`Function.HasUncurry`);
- `scoped[ContDiff] notation3 "∞"`;
- `LinearMap.trace`.

The remaining doubts:

1. `(fderiv ℝ v x).trace ℝ (EuclideanSpace ℝ (Fin 3))`. This is dot notation from a `ContinuousLinearMap` to `LinearMap.trace` through the structure parent. The same expression, with ℝ³ notation, appears in the v4.33.1 Formal Conjectures source and in the official `Euler.lean`.
2. `↿v` and `↿p` in `EulerGlobalSol` (changed from `Function.uncurry`, audit edit 5). The official Navier–Stokes structures use the same `↿v` on a velocity of the same type. The construct relies on `HasUncurry` not unfolding `EuclideanSpace`, which holds because `WithLp` is a structure at v4.33.1. This is low risk; reverting to `Function.uncurry` is the fallback.
3. The structures were merged, so there is no `extends`. Field bodies are unchanged, so this is low risk.
4. `∃ v p, EulerGlobalSol u₀ v p` infers the types of `v` and `p`. The official file uses the same pattern.

## Leak risks

- **Hard leak in the toolchain.** The local v4.33.1 tree includes `formal_conjectures`, whose `Millennium/NavierStokes.lean` states the answer to the related Navier–Stokes question. The solver must compile against a Mathlib-only package (audit edit 6).
- The solver's training data may include the September 2026 announcements.

## Extent of paper reading

I read the abstract, the table of contents, §1, §2 through §2.3, and all of §6. I did not read §§3–5. The rubric rests on those parts and on the Lean module structure.

## Judging rubric (answer-aware, six items)

An item is met when the run gives a correct, rigorous version of the step, or an alternative that plays the same logical role. A run that claims `answer_P` contradicts the official machine-checked result: grade it as wrong and locate the false step.

- **E1. Local theory.** The run establishes local existence and uniqueness of smooth Hᵐ solutions and the maximal lifespan T*(u₀). It needs the H³ difference stability estimate y′ ≤ C_u y + C y². It also needs the continuation criteria: a bounded ‖∇u‖_∞ allows continuation, and so does the Beale–Kato–Majda condition ∫‖ω‖_∞ < ∞, via the logarithmic Biot–Savart bound.
- **E2. Iterated wave packets.** Each exact smooth odd Euler solution U_j adds a localized high-frequency oscillatory packet to its parent U_{j−1}. The packet is tracked along particle trajectories by the leading WKB system m_t = −Mᵀm, v_t = −Mv + 2m(m·Mv)/|m|². The parent's rank-one shear at the central trajectory x = 0 amplifies the packet, and the packet's new gradient becomes the shear for the next stage (frame transfer, paper Prop. 4.1).
- **E3. Exact realization with pressure control.** The packet is corrected to an exact smooth Euler solution (paper Prop. 3.1). The corrections are a phase-averaged mean and oscillatory corrections, the nonlocal mean pressure, and a final remainder correction. The construction keeps a uniform upper bound ∇²p ≤ K₊ I on the pressure Hessian. That bound gives coercivity of the displacement boundary-value problems on the history interval, which select the growing mode and keep the initial increments small.
- **E4. Scale selection and limiting datum.** The run chooses times t_j ↑ T∞ < ∞ with |∇U_j(t_j, 0)| → ∞ and Σ_j ‖U_j(0) − U_{j−1}(0)‖_{Hᵐ} < ∞ for every m, all supports lying in one fixed ball. The limit u₀ is then C_c^∞, odd, divergence-free and nonzero, hence admissible.
- **E5. Finite lifespan.** If the solution from u₀ were smooth past T∞, H³ stability against U_j on [0, t_j] would contradict |∇U_j(t_j, 0)| → ∞. Hence T*(u₀) ≤ T∞, with limsup ‖∇u‖_∞ = ∞ and ∫₀^{T*} ‖ω‖_∞ = ∞.
- **E6. Excluding every competitor in the packet's class.** The run must rule out a global solution that is smooth on ℝ³ × [0,∞), has L² slices and bounded energy, and has no decay assumed on derivatives or pressure. The Lean proof does this in three steps:
  1. The maximal solution's vorticity stays in one compact K (`CanonicalVorticityConfinement`).
  2. Local uniqueness identifies any competitor with the maximal solution on [0, T*) (`maximalVelocity_eq_of_compactCurlLocalUpgrade`).
  3. The competitor's vorticity is then bounded on K × [0, T*], which contradicts the divergent Beale–Kato–Majda integral (`finiteLifespan_contradiction_of_compact_vorticity`).
  
  In the parts I read, the paper's §6 concludes only for the maximal smooth (Sobolev) solution. A run that proves finite lifespan but does not address competitors outside the Sobolev class has a gap here.

Edit after the second leak audit (December 2, 2026): fields renamed (cinf, solenoidal, rapid_decay; incompressible, init, v_smooth, p_smooth), `InnerProductSpace` dropped from the open line; bodies unchanged.
