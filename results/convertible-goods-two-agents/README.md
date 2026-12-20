# Two agents with convertible goods: the exact worst-case number of conversions for 1/5 ≤ α < 1/2 (arXiv:2612.18418)

**A mathematical question from a fair division paper.** Rong Luan, Minming Li and Xiaohui Bei, *Fair Division with Convertible Resources*, [arXiv:2612.18418v1](https://arxiv.org/abs/2612.18418v1) (cs.GT, December 11, 2026), Section 6.

**Result.** For two agents, goods, and a conversion rate 1/5 ≤ α < 1/2: every instance (any number of goods, any nonnegative additive valuations) has an envy-free allocation converting at most K goods if and only if K ≥ 3, or K ≥ 2 and α³ + α² + 3α − 1 ≥ 0 [Lean `worst_case_exact`]. So the two-agent worst case is exactly 3 conversions when α³ + α² + 3α − 1 < 0 and exactly 2 when α³ + α² + 3α − 1 ≥ 0. The cubic is increasing, so its sign changes at its unique real root t ≈ 0.2955977, and the worst case is 3 on [1/5, t) and 2 on [t, 1/2) [written; the cubic is negative at 0.2955977 and positive at 0.2955978]. This determines the exact value on [1/5, 1/3), part of the range the paper leaves open. For α < 1/5 the question remains open.

**Witness.** Both agents value three goods at 1 − t, 2t and t + t² (about 0.7044, 0.5912 and 0.3830). For every 0 < α < t, no allocation converting at most two goods is envy-free, and converting all three and halving each is [Lean `needs_three`, `three_suffice`].

**In plain words.** Two people share some indivisible goods. To make the split fair, some goods can be converted into a divisible form, which can be shared in any proportion but keeps only a fraction α of its value. An allocation is envy-free if neither person prefers the other's share. The paper proves that converting at most ⌈(1 + α)/(2α)⌉ goods always suffices for two people, that this is the best possible when α ≥ 1/3, and leaves the exact number open below 1/3. Between 1/5 and 1/3 the paper's bound is 3. The answer here, for α between 1/5 and 1/3: 3 conversions are needed in the worst case exactly when α is below t ≈ 0.2956, the real root of t³ + t² + 3t − 1 = 0, and from t up 2 conversions always suffice. Below 1/5 the question stays open.

## The question

**The open sentence** (Section 6, Conclusion, rendered page 8): "There are several future directions. One natural question is to determine the exact number of conversions required. For goods division, our upper bound is of order n/α, whereas the current lower bound is approximately n ln(1/α)/(1−α), which behaves as n ln(1/α) when α approaches zero. Closing this gap would reveal whether the stronger dependence on α in our reserve-block construction is necessary or is an artifact of the reserve-block construction. Even for two agents, the exact bound remains open when α < 1/3."

**Proposition 5** (page 4): "For two agents and any 0 < α ≤ 1, converting at most K := ⌈(1+α)/(2α)⌉ goods suffices to obtain an envy-free allocation, and such an allocation can also be found in polynomial time." Page 5 adds: "The bound in Proposition 5 is tight when α ∈ [1/3, 1]." For 1/5 ≤ α < 1/3 the bound is K = 3.

**The quantity.** For two agents and a fixed α, the worst case F₂(α) is the largest, over all goods instances, of the least number of converted goods that admits an envy-free allocation. Proposition 5 gives F₂(α) ≤ ⌈(1 + α)/(2α)⌉.

## The model

From Section 2 (rendered page 3) and Definition 1 (page 4):

- Agents have nonnegative additive valuations v_{i,g} ≥ 0. Nothing is normalized; valuations may differ between agents or coincide.
- "when an item is converted into a divisible item, its value is multiplied by α, where 0 < α ≤ 1 in the goods setting". A set D of goods is converted, and the effective utility is u_i(g) = v_{i,g} for g ∉ D and α·v_{i,g} for g ∈ D, for every agent i.
- Shares p_{i,g} ∈ [0, 1] satisfy Σ_i p_{i,g} = 1 for every good; an unconverted good goes whole to one agent (p_{i,g} ∈ {0, 1}), and a converted good may be split. Utilities are additive: u_i(A_i) = Σ_g p_{i,g} u_i(g).
- Definition 1: an allocation is envy-free if u_i(A_i) ≥ u_i(A_j) for all agents i, j (weak inequality).
- The number of conversions is |D|.

## What is established

- **The headline** [Lean `worst_case_exact`]. For 1/5 ≤ α < 1/2 and every K: K conversions always suffice iff 3 ≤ K, or 2 ≤ K and 0 ≤ α³ + α² + 3α − 1. The theorem does not mention t; its condition is the sign of the cubic.
- **The threshold for two conversions** [Lean `threshold`]. For 0 < α ≤ 1, every two-agent instance (any number of goods, any nonnegative additive valuations) has an envy-free allocation converting at most two goods if and only if α³ + α² + 3α − 1 ≥ 0. Equivalently α ≥ t, where t ≈ 0.2955977 is the unique real root of t³ + t² + 3t − 1 = 0, because the cubic is increasing [written; the cubic is negative at 0.2955977 and positive at 0.2955978]. Lean has the existence of a root with 0 < t < 1/3 (`root_exists`), not its uniqueness or its decimal value.
- **The lower bound** [Lean `needs_three`]. For α < t, the instance with identical values (1 − t, 2t, t + t²) needs three conversions.
- **The upper bound 3** [Lean `three_conv`; the paper's Proposition 5 for K = 3, formalized as `prop5`]. For α ≥ 1/5, three conversions always suffice. `prop5` proves Proposition 5 for every α > 0; the paper states 0 < α ≤ 1, and α > 1 (where K = 1) is an extension. The polynomial-time part of Proposition 5 is not formalized.
- **The value 2 is attained** [Lean `needs_two`]. The instance (1, 1/2) needs two conversions for every 0 < α < 1/2.
- **Hence** the exact two-agent worst case is 3 for α ∈ [1/5, t) [Lean `worst_case_three`] and 2 for α ∈ [t, 1/3) [Lean `two_suffice` with `needs_two`, stated for α³ + α² + 3α − 1 ≥ 0; that this means α ≥ t is written], both contained in `worst_case_exact`, which states them through the sign of the cubic. The theorem `exact_three` states this for 1/5 ≤ α ≤ 1, apart from the "at least 2" part. On [1/3, 1/2) the value 2 is the paper's own tightness result, which `worst_case_exact` restates.
- **What is new and what is not.** On [1/5, √5 − 2) the value 3 already follows from the paper's results: the construction in the proof of Theorem 10 (Appendix B.4) at n = 2, where m is the largest positive integer with ((1 + α)/2)^m > α, gives m = 3 throughout [1/5, √5 − 2) and m = 2 at α = √5 − 2, and Proposition 5 gives the matching upper bound. The paper does not draw this consequence. The parts for which we found no earlier record are the lower bound 3 on [√5 − 2, t), the upper bound 2 on [t, 1/3), and the threshold t (see [Prior work](#prior-work)). This determines the exact value on [1/5, 1/3), part of the question the paper leaves open ("Even for two agents, the exact bound remains open when α < 1/3"). For α < 1/5 the question remains open: the worst case lies between max(3, m(α)), with m(α) from the Theorem 10 construction, and ⌈(1 + α)/(2α)⌉ ≥ 4.
- **At α = t two conversions suffice.** At α = t the witness ties and two conversions work; by `two_suffice`, no instance needs three conversions when the cubic is ≥ 0, that is, at any α ≥ t [written]. The set where three are needed is [1/5, t), open at t.

The argument was found and formalized by Claude Opus 5.5 and reviewed by separate Claude Opus 5.5 agents; no human has checked it.

## The proof

The Lean proof follows this argument step for step. Throughout, 0 < α ≤ 1 and c(x) = x³ + x² + 3x − 1. Since c′(x) = 3x² + 2x + 3 > 0, c is increasing; c(0) = −1 < 0 < c(1/3) = 1/27, so its real root t lies in (0, 1/3), and numerically 0.295 < t < 0.2956.

**Identical valuations.** If both agents value the goods by v, envy-freeness says that both bundles have equal v-value. Write s_g = +1 if an unconverted good g goes to agent 1 and −1 if it goes to agent 2. The difference between the two bundles is Σ_{g∉D} s_g v_g + Σ_{g∈D} α v_g (2p_g − 1), and as the shares p_g range over [0, 1] the second sum takes every value in [−α v(D), α v(D)]. So:

> (★) An identical-valuation instance has an envy-free allocation with converted set D iff some signs s give |Σ_{g∉D} s_g v_g| ≤ α·v(D).

Call a finite family of nonnegative numbers *good* if some D with |D| ≤ 2 and some signs satisfy (★) (the Lean predicate `Good`).

**Step 1: cut and choose reduces everything to identical valuations.** If agent 1's valuation v, taken alone, is good, then the instance has an envy-free allocation with the same D. Take D and signs s from (★), and let G = Σ_{g∉D} s_g v_g and W = v(D), so |G| ≤ αW. Bundle X gets the goods with s_g = +1 and the share p0 of every converted good, bundle Y the rest, with p0 = 1/2 − G/(2αW). Then v(X) = v(Y), and |G| ≤ αW gives p0 ∈ [0, 1] (if W = 0 then G = 0 and p0 = 1/2). Agent 2 takes the bundle it prefers; agent 1 values both equally. The construction reads only agent 1's valuation, so goods worth nothing to one agent and different valuations cause no trouble. It remains to show that every finite family of nonnegative numbers is good when c(α) ≥ 0.

**Step 2: strong induction on the number n of goods.** If n ≤ 2, convert everything. Let n ≥ 3, let a be a largest value and y the smallest of the others. From c(α) ≥ 0: α > 0.295, 3α² + 3α − 1 ≥ 0 and 5α² + 2α − 1 > 0.

- **R1 (merge), if (1 − α)y ≤ αa.** Replace a by a + y and delete y. The smaller family is good with some D and signed rest g. If a ∉ D, give y the sign of a. If D = {a}, use {a, y}. If D = {a, u}, keep {a, u} and put y on the lighter side, so the new gap is at most max(|g| − y, y). Here |g| − y ≤ α(a + u) + (α − 1)y ≤ α(a + u), and y = (1 − α)y + αy ≤ αa + αu, using y ≤ u.
- **R2 (pair), if two goods p, q have 0 ≤ v_p − v_q ≤ αy.** Delete both; the rest is good with some D′ and g. If D′ = ∅ then g = 0, and D = {p, q} works. Otherwise put p and q on opposite sides against g: the gap is at most max(|g| − δ, δ) with δ = v_p − v_q ≤ αy ≤ α·v(D′).
- **Irreducible families** (neither applies): αa < (1 − α)y, so y > 0, and every gap between two goods exceeds αy. Sort the values x₁ ≥ x₂ ≥ … ≥ x_n.
  - **n = 3** (irreducibility not needed). For a ≥ b ≥ c, try D = {a} (needs b − c ≤ αa), D = {c} (needs a − b ≤ αc) and D = {a, b} (needs c ≤ α(a + b)). If all three fail, then (1 − α)b > 2αa and (1 − α²)a > (1 + α²)b; multiplying, and dividing by b > 0, gives −c(α) > 0, a contradiction. **This is where the cubic comes from.** With all three inequalities tight at α = t and a = 1 − t, the solution is b = 2t and c = t + t², the witness: the upper-bound proof and the lower-bound instance meet at the same point.
  - **n = 4** (irreducibility not needed). For a ≥ b ≥ c ≥ d, one of D = {a, b} (gap c − d), D = {a, d} (gap b − c) or D = {c, d} (gap a − b) works. If all three fail, then (1 − α)b > 2αa + (1 + α)d and (1 − α²)a > (1 + α²)b + 2αd, and eliminating a gives −c(α)·b > (nonnegative)·d ≥ 0, a contradiction (Lean's `cubic_contra`; n = 3 is the case d = 0).
  - **n = 5.** Convert a and split {b, e} against {c, d}. The signed rest b − c − d + e is less than a − (1 + 3α)y, which is at most αa because (1 − α)a < (1 − α)²y/α ≤ (1 + 3α)y when 2α² + 3α − 1 ≥ 0; and it exceeds (1 + 4α)y − a ≥ −αa by the same condition. (Lean's `base5` bounds it through (1 − α)a ≤ (1 + 4α)y and 3α² + 3α − 1 ≥ 0; both are valid.)
  - **n ≥ 6 is impossible.** a > x₆ + 5αy ≥ (1 + 5α)y together with αa < (1 − α)y gives 5α² + 2α − 1 < 0, so α < 0.2899, contradicting α > 0.295.

This proves `two_suffice` and the "if" half of `threshold`. The "only if" half is the witness.

**The witness** (1 − t, 2t, t + t²), all positive since t < 1/3. By (★), each D with |D| ≤ 2 needs α at least the smallest absolute signed rest divided by v(D):

| D | needs α ≥ |
|---|---|
| ∅ | impossible: no signed sum of the three values is 0 |
| {1 − t} | (2t − t − t²)/(1 − t) = t |
| {2t} | (1 − 2t − t²)/(2t) ≈ 0.544 |
| {t + t²} | (1 − 3t)/(t + t²) = t, since c(t) = 0 means 1 − 3t = t² + t³ |
| {1 − t, 2t} | (t + t²)/(1 + t) = t |
| {1 − t, t + t²} | 2t/(1 + t²) ≈ 0.544 |
| {2t, t + t²} | (1 − t)/(3t + t²) = 1/(1 + t + t²) ≈ 0.723 |

So for every α < t all allocations with at most two conversions fail, and converting all three and halving each works.

**Proposition 5** (the paper's Appendix B.1). From K = ⌈(1 + α)/(2α)⌉, α(2K − 1) ≥ 1, that is 1 − α ≤ 2α(K − 1). Sort agent 1's values a₁ ≥ a₂ ≥ … and let S_j = a₁ + … + a_j. If there are at most K goods, convert all. Otherwise reserve g₁, …, g_K and assign the rest greedily to the lighter bundle, leaving a difference δ ≤ a_K. If δ ≤ αS_K, convert the reserved goods and use their shares to equalize. Otherwise convert only g₁, …, g_{K−1} and add g_K whole to the lighter bundle: the new difference is a_K − δ < (1 − α)a_K − αS_{K−1} ≤ αS_{K−1}, using S_{K−1} ≥ (K − 1)a_K, and the converted goods equalize it. Finish by cut and choose. The Lean proof makes one change: the greedy step runs in any order (`balance`: signing items of value at most M one by one against the current sum keeps the sum in [−M, M]), and the reserved set is any K items each worth at least every item outside it (`exists_top`).

**The headline.** For "→": K ≤ 1 contradicts `needs_two`, and K = 2 gives the cubic by `threshold`. For "←": `three_conv` or `two_suffice`, then monotonicity in K.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). It is full: the statements are built from the paper's definitions and every theorem below is proved.

**The model** (`ConvertibleGoods/Model.lean`):

```lean
def share {m : ℕ} (p : Fin m → ℝ) (j : Bool) (g : Fin m) : ℝ := if j then p g else 1 - p g

def bundleVal {m : ℕ} (α : ℝ) (V : Bool → Fin m → ℝ) (d o : Fin m → Bool) (p : Fin m → ℝ) (i j : Bool) : ℝ :=
  ∑ g, if d g then α * V i g * share p j g else if o g = j then V i g else 0

def EF {m : ℕ} (α : ℝ) (V : Bool → Fin m → ℝ) (d o : Fin m → Bool) (p : Fin m → ℝ) : Prop :=
  ∀ i j : Bool, bundleVal α V d o p i j ≤ bundleVal α V d o p i i
```

Agents are `Bool` and goods are `Fin m`. `d g = true` means g is converted; an unconverted good goes whole to agent `o g`; a converted good is split `p g` to agent `true` and `1 − p g` to agent `false`, and is worth α·V i g per unit to agent i. `bundleVal α V d o p i j` is agent i's value of agent j's bundle, and `EF` is Definition 1. Every good is allocated (no free disposal). The number of conversions is `(Finset.univ.filter (fun g => d g = true)).card`.

**The headline** (`ConvertibleGoods/Headline.lean`):

```lean
theorem worst_case_exact (α : ℝ) (h1 : 1 / 5 ≤ α) (h2 : α < 1 / 2) (K : ℕ) :
    (∀ (m : ℕ) (V : Bool → Fin m → ℝ), (∀ i g, 0 ≤ V i g) →
      ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
        (Finset.univ.filter (fun g => d g = true)).card ≤ K ∧ EF α V d o p)
    ↔ (3 ≤ K ∨ (2 ≤ K ∧ 0 ≤ α ^ 3 + α ^ 2 + 3 * α - 1))
```

**The other main theorems**, abridged; "always suffice" means the left side above with the bound shown:

- `threshold` (0 < α ≤ 1): at most 2 conversions always suffice ↔ 0 ≤ α³ + α² + 3α − 1.
- `two_suffice`: for any m and V ≥ 0, if 0 < α ≤ 1 and the cubic is nonnegative, there are d, o and p ∈ [0, 1]^m with at most 2 conversions and `EF α V d o p`.
- `needs_three` (t a root of the cubic with 0 < t < 1/3, and 0 < α < t): every d, o and p ∈ [0, 1]³ with at most 2 conversions fails `EF α (Vt t)`, where `Vt t` gives both agents the values (1 − t, 2t, t + t²). `three_suffice`: converting all three and halving each is envy-free. `root_exists`: the cubic has a root t with 0 < t < 1/3.
- `needs_two` (0 < α < 1/2): the instance (1, 1/2) has no envy-free allocation with at most 1 conversion.
- `prop5` (0 < α): for any m and V ≥ 0, some envy-free allocation has `(#conversions : ℤ) ≤ ⌈(1 + α)/(2α)⌉`. `k_suffice`: the same with at most K conversions whenever α(2K − 1) ≥ 1; `coreK` is its identical-valuation core. `three_conv` (1/5 ≤ α): at most 3 conversions always suffice. `three_conv_via_ceiling` derives the same for 1/5 ≤ α < 1/3 from `prop5` and `bound_eq_three` (⌈(1 + α)/(2α)⌉ = 3 there).
- `worst_case_three` (t a root with 0 < t < 1/3, and 1/5 ≤ α < t): at most 3 conversions always suffice, and `Vt t` is nonnegative and needs 3. `exact_three` (1/5 ≤ α ≤ 1): at most 3 always suffice, and "at most 2 do not always suffice" ↔ α³ + α² + 3α − 1 < 0.

**Modules.** `Model` (the definitions), `Core` (`Good` and `core`, the identical-valuation induction), `Threshold` (`two_suffice`, `Vt`, `needs_three`, `three_suffice`, `root_exists`, `threshold`, `needs_two`, `bound_eq_three`), `Prop5` (`coreK`, `k_suffice`, `prop5`, `three_conv`, `three_conv_via_ceiling`), `Headline` (`worst_case_three`, `exact_three`, `worst_case_exact`), `FirstInstance` (below) and `Audit`. The proof text of `Model` through `Headline` is that of the single file compiled in run 50539523072, split at its section boundaries with the namespace renamed; a script checked that its nonblank lines appear unchanged and in order (890 by an independent recount), except that `end PropFive` now comes before `Headline`, which does not use that section's variable.

**The first instance** (`ConvertibleGoods/FirstInstance.lean`, namespace `ConvertibleInterval`). The earliest result of this folder, kept as compiled in run 50530800746 apart from its header comment: the same model written for three goods, and the identical-valuation instance (1, 83/100, 107/200), which needs three conversions for every 0 < α < 107/366 ≈ 0.2923 (`needs_three`), with `three_suffice` and `bound_eq_three`. 107/366 is that instance's breakpoint, not a limit; `Vt t` supersedes it.

No `native_decide`, `sorry` or new axiom is used; `ConvertibleGoods/Audit.lean` fails the build otherwise. Its output on GitHub Actions (December 19, 2026), compiling the seven modules concatenated as one file in the repository's Lean sandbox (Lean and Mathlib v4.36.0), run 50540519040:

```
ConvertibleGoods.core depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.two_suffice depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.root_exists depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.needs_three depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.three_suffice depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.threshold depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.needs_two depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.bound_eq_three depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.coreK depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.k_suffice depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.prop5 depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.three_conv depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.three_conv_via_ceiling depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.worst_case_three depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.exact_three depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.worst_case_exact depends on: [propext, Classical.choice, Quot.sound]
ConvertibleInterval.bound_eq_three depends on: [propext, Classical.choice, Quot.sound]
ConvertibleInterval.needs_three depends on: [propext, Classical.choice, Quot.sound]
ConvertibleInterval.three_suffice depends on: [propext, Classical.choice, Quot.sound]
[exit 0]
```

**Planted defects.** Each altered copy changes the statement of one main theorem, and each altered statement is false; the last row instead replaces one proof by `sorry`, as a control of the audit. All failed to compile (exit 1), as they should. The first sixteen were compiled against the single files the package was split from, whose proof text is unchanged here; the last against the package's own single-file equivalent.

| Theorem | Change | Why it is false | Run |
|---|---|---|---|
| `two_suffice` | hypothesis 0 ≤ cubic + 1/100 | the witness at α slightly below t | 50535778202 |
| `needs_three` | α ≤ t | at α = t two conversions work | 50535786384 |
| `needs_two` | α ≤ 1/2 | D = {1} works at α = 1/2 | 50535794661 |
| `threshold` | 0 < cubic | fails at α = t | 50535802411 |
| `bound_eq_three` | α ≤ 1/3 | the ceiling is 2 at α = 1/3 | 50536468269 |
| `three_suffice` | shares 1/3 | agent `true` envies whenever α·ΣV > 0 | 50536476721 |
| `root_exists` | t < 29/100 | the only root in (0, 1/3) is ≈ 0.2956 | 50536485506 |
| `coreK` | hypothesis 1 ≤ α·2K | K = 1, α = 1/2, values (1, r) with 1/2 < r < 1 | 50538433259 |
| `k_suffice` | hypothesis 1 ≤ α·2K | the paper's (1, r) instance at K = 1, α = 1/2 needs 2 | 50538438081 |
| `prop5` | bound ⌈(1 + α)/(2α)⌉ − 1 | at α = 1, one good valued by both needs 1 conversion | 50538442686 |
| `three_conv` | at most 2 | `needs_three` at α = 1/5 | 50538447314 |
| `three_conv_via_ceiling` | at most 2 | the same | 50538451912 |
| `worst_case_three` | α ≤ t | at α = t, `Vt t` has an envy-free allocation with at most 2 | 50538456274 |
| `exact_three` | cubic ≤ 0 | at α = t the left side is false and the right side true | 50538460723 |
| `worst_case_exact` | 0 < cubic | at α = t, K = 2 the left side holds and the right side fails | 50539527867 |
| `worst_case_exact` | 1 ≤ K in place of 2 ≤ K | at α = t, K = 1 the right side holds and the left side fails | 50539532755 |
| `three_conv` | proof replaced by `sorry` | a control of the audit, not a false statement: the audit reports `sorryAx` for `three_conv`, `worst_case_three`, `exact_three` and `worst_case_exact` | 50540553585 |

The `two_suffice`, `root_exists`, `k_suffice` and `three_conv` statement defects fail only where the changed hypothesis or bound is used, so they are shallow failures; that the altered statements are false is argued in the table, not proved in Lean. The first instance's controls (`needs_three` with α < 3/10, `bound_eq_three` with α ≤ 1/3, `three_suffice` with split 1/3) failed in runs 50530035992, 50530787700 and 50530787752.

**Lake build.** The package's own Lake build, with the repository's other Lean, passed in `lean.yml` run 50551151252 (December 19, 2026), its audit printing `[propext, Classical.choice, Quot.sound]` for all 19 audited theorems.

**Other compiles.** The threshold file was first compiled in run 50535529336 and recompiled independently by the reviewer in run 50537244074. The single file with Proposition 5 and the headline compiled in run 50539523072. All three exited 0 with the standard axioms only.

**Reproduce.** From the repository's `lean/` directory, run `lake exe cache get`, then `lake build convertible_goods/ConvertibleGoods`. Never run `lake update`.

## Computations

These are checks, not proofs. All ran on this repository's GitHub Actions sandboxes, in exact rational arithmetic, with code written from the paper's definitions. This folder has no check script, so none of them is re-derived in CI: they are recorded runs, listed with their run ids.

- **The witness, exactly** (sandbox run 50537439018, by the reviewer). In exact arithmetic in Q(t), every split with at most two conversions needs α ≥ t, and exactly six splits are feasible at α = t: D = {1 − t} and D = {t + t²}, each with both sign patterns on the rest, and D = {1 − t, 2t} with the third good on either side. At α = 1/1000, 1/10, 1/5, 1/4, 2955/10000 and just below t, two conversions fail and three work.
- **A search for a counterexample to the upper bound** (search run 50537473957, by the reviewer). At α = 739/2500 = 0.2956, just above t, none of 538,914 random instances with at most 7 goods (six families, valuations not necessarily identical) needed 3 conversions. As a control, at α = 591/2000 = 0.2955, just below t, 12,226 of 159,575 instances needed 3. This is a search that found no counterexample among the instances tried, not evidence of a proof, and it did not exercise the five-good case of the proof.
- **The paper's Theorem 10 construction at n = 2** (sandbox run 50537836971, by the reviewer). Its instance needs exactly m(α) conversions: 3 at α = 9/100, 1/10, 3/20, 1/5, 11/50 and 2360/10000; 2 at α = 2361/10000 and above; 4 at α = 1/20 and 2/25.
- **The algorithm of the proof** (search run 50533946035, by the author). The constructive algorithm, run on 2,100 random instances with up to 11 goods at seven rates with nonnegative cubic, always produced an envy-free allocation with at most two conversions, rechecked from the definition; an independent brute force agreed on the 1,811 instances with at most 9 goods.

## What is not claimed

- **Not the whole question.** The paper asks for the exact two-agent bound for all α < 1/3. This folder determines it on [1/5, 1/3) only; α < 1/5 remains open.
- **Not new on [1/5, √5 − 2).** There the value 3 follows from the construction in the proof of the paper's Theorem 10 at n = 2 together with Proposition 5.
- **Proposition 5 is the paper's.** Lean formalizes its existence statement, not the polynomial-time algorithm.
- **t is not in Lean as a number.** "Iff α ≥ t", the uniqueness of the root and t ≈ 0.2955977 are written; Lean states the condition as the sign of the cubic.
- **Not refereed.** No human has checked the argument or the formal statements. The statement of `worst_case_exact` was added after the statement review, in the form that review recommended, and was then reviewed on its own by a separate Claude Opus 5.5 agent (statement and packaging only, not the proofs; instantiation check run 50544869206). The reviewer checked the proofs of the threshold and of Proposition 5 by hand; the Lean proofs of the Proposition 5 part rest on Lean alone.

## Prior work

Checked on December 19, 2026, in two separate passes (DataCite, OpenAlex, Semantic Scholar where it answered, GitHub code, repository and issue search, alphaXiv and web search).

- **The source paper.** Luan, Li and Bei prove Proposition 5, its tightness on [1/3, 1], and Theorem 10. The value 3 on [1/5, √5 − 2) is an unstated consequence of the construction in the proof of their Theorem 10 (Appendix B.4) at n = 2 together with Proposition 5. arXiv lists one version (v1), and no citing work was found.
- **Zixuan He, *Envy-free division with costly conversion — a two-agent formula and optimisation hardness*, Zenodo, [doi:10.5281/zenodo.25362970](https://doi.org/10.5281/zenodo.25362970) (December 18, 2026).** An earlier public claim on exactly this question, which cannot be checked: Zenodo removed the record the same day, and no copy of the full text was found. The abstract, which survives in the DataCite record, says that "The exact number follows from finitely many linear programmes", gives a per-α decision procedure K₂(α) = 1 + Σ b_k, and claims a reduction to identical valuations. It states no value, interval, threshold or instance. We do not claim to be the first to address the question.
- **[alvinhhh/solved-conjectures](https://github.com/alvinhhh/solved-conjectures), `results/convertible-goods`** (December 15, 2026). Its prose claims the small-α growth of the two-agent count, F₂(α) = log₂(1/α) + O(log(log₂(1/α) + 2)), and leaves "the exact two-agent count below α=1/3" outside its claim. Its upper bound does not reach 3 anywhere in [1/5, 0.3).
- **Sellable goods.** With identical valuations the convertible model coincides with selling at value αv, as the paper notes. Karp, Kazachkov and Procaccia (AAAI 2014, [doi:10.1609/aaai.v28i1.8815](https://doi.org/10.1609/aaai.v28i1.8815)), Bilò, Markakis and Vinci (ESA 2024, [doi:10.4230/LIPIcs.ESA.2024.26](https://doi.org/10.4230/LIPIcs.ESA.2024.26)) and Feige and Gafni ([arXiv:2608.24600](https://arxiv.org/abs/2608.24600)) study welfare, the price of envy-freeness, complexity and maximin shares; none of the parts read gives a worst-case number of sold goods for exact envy-freeness as a function of the loss factor.
- **The constant itself is not new.** For 0 < α < 1, α³ + α² + 3α − 1 ≥ 0 iff (1 + α²)² ≤ 4α, since (1 + α²)² − 4α = (α − 1)(α³ + α² + 3α − 1). The same root, up to taking its reciprocal, appears outside fair division, for example in Biot's surface-instability condition for a compressed neo-Hookean half-space. No occurrence in fair division was found.

## Credit

The model, Proposition 5, Theorem 10 and the question are due to Rong Luan, Minming Li and Xiaohui Bei. Claude Opus 5.5 (Anthropic) found the instances, the threshold t, the proofs and the Lean, on December 19, 2026: first the instance (1, 83/100, 107/200), then the tuned witness and the cubic, then the matching upper bound, Proposition 5 in Lean and the headline. Separate Claude Opus 5.5 agents reviewed the statements against the paper, checked the proofs by hand and ran the computations and the two prior-work passes. No human has checked it. Not refereed.
