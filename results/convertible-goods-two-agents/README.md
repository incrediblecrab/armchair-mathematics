# Two agents with convertible goods: the exact worst-case number of conversions for α₄ ≤ α < 1/2, α₄ ≈ 0.0594 (arXiv:2612.18418)

**A mathematical question from a fair division paper.** Rong Luan, Minming Li and Xiaohui Bei, *Fair Division with Convertible Resources*, [arXiv:2612.18418v1](https://arxiv.org/abs/2612.18418v1) (cs.GT, December 11, 2026), Section 6.

**Result.** For two agents, goods, and a conversion rate 0 < α < 1/2 with 3α³ − 3α² + 17α − 1 ≥ 0: every instance (any number of goods, any nonnegative additive valuations) has an envy-free allocation converting at most K goods if and only if K ≥ 4, or K ≥ 3 and α³ + α² + 7α − 1 ≥ 0, or K ≥ 2 and α³ + α² + 3α − 1 ≥ 0 [Lean `worst_case4`]. The three cubics are increasing, with unique real roots α₄ ≈ 0.0594094, α₃ ≈ 0.1396806 and t ≈ 0.2955977, so the two-agent worst case is exactly 4 on [α₄, α₃), 3 on [α₃, t) and 2 on [t, 1/2) [written; each cubic is negative at the lower and positive at the upper of the two decimals 0.0594093 and 0.0594094, 0.1396805 and 0.1396806, 0.2955977 and 0.2955978]. Below α₄ at least five conversions are needed [Lean `threshold4`]. This determines the exact value on [α₄, 1/3), part of the range the paper leaves open. For α < α₄ the question remains open.

**Witnesses.** Both agents value three goods at 1 − t, 2t and t + t² (about 0.7044, 0.5912 and 0.3830). For every 0 < α < t, no allocation converting at most two goods is envy-free, and converting all three and halving each is [Lean `needs_three`, `three_suffice`]. For each α with α³ + α² + 7α − 1 < 0, the identical-valuation instance V4(α) = (4, α² + 3, 2α + 2, (5 + α + 3α² − α³)/4) needs four conversions [Lean `needs_four`], and for each α with 3α³ − 3α² + 17α − 1 < 0, V5(α) = (8, 3α² − 2α + 7, 4α + 4, 3 + 5α − 16α² + 3α³ − 3α⁴, 2 − 2α) needs five [Lean `needs_five`]. Unlike the first witness, V4(α) and V5(α) depend on α.

**In plain words.** Two people share some indivisible goods. To make the split fair, some goods can be converted into a divisible form, which can be shared in any proportion but keeps only a fraction α of its value. An allocation is envy-free if neither person prefers the other's share. The paper proves that converting at most ⌈(1 + α)/(2α)⌉ goods always suffices for two people, that this is the best possible when α ≥ 1/3, and leaves the exact number open below 1/3. Between 1/5 and 1/3 the paper's bound is 3. The answer here, for α between α₄ ≈ 0.0594 and 1/3: from t ≈ 0.2956 (the real root of t³ + t² + 3t − 1 = 0) up, 2 conversions always suffice; from α₃ ≈ 0.1397 (the real root of α³ + α² + 7α − 1 = 0) up, 3 always suffice; from α₄ (the real root of 3α³ − 3α² + 17α − 1 = 0) up, 4 always suffice; and each of these is the least number that works on its range. Below α₄ the question stays open: at least 5 conversions are then needed.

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

- **The headline** [Lean `worst_case4`]. For 0 < α < 1/2 with 0 ≤ 3α³ − 3α² + 17α − 1 and every K: K conversions always suffice iff 4 ≤ K, or 3 ≤ K and 0 ≤ α³ + α² + 7α − 1, or 2 ≤ K and 0 ≤ α³ + α² + 3α − 1. The theorem mentions no root; its conditions are the signs of the three cubics. It contains `worst_case_small` (the same for α³ + α² + 7α − 1 ≥ 0, where the case 4 ≤ K drops out) and `worst_case_exact` (the earlier statement for 1/5 ≤ α < 1/2: K conversions always suffice iff 3 ≤ K, or 2 ≤ K and 0 ≤ α³ + α² + 3α − 1), which Lean proves separately.

**Three and four conversions, small α.** For two agents and every α > 0: every instance (any number of goods, any nonnegative additive valuations) has an envy-free allocation converting at most three goods if and only if α³ + α² + 7α − 1 ≥ 0 [Lean `threshold3`], and converting at most four goods if and only if 3α³ − 3α² + 17α − 1 ≥ 0 [Lean `threshold4`]. Both cubics are increasing, so these conditions mean α ≥ α₃ ≈ 0.1396806 and α ≥ α₄ ≈ 0.0594094, their unique real roots [written; the first cubic is negative at 0.1396805 and positive at 0.1396806, the second negative at 0.0594093 and positive at 0.0594094]. Exactly, α₃ = ψ⁻⁷ for the plastic number ψ (ψ³ = ψ + 1) [written]. For α ≥ 1/5 the upper bound 3 is the paper's Proposition 5; the upper bounds 3 on [α₃, 1/5) and 4 on [α₄, α₃) are new [Lean `three_suffice_small`, `four_suffice_small`]. The lower bounds come from identical-valuation instances that depend on α: V4(α) = (4, α² + 3, 2α + 2, (5 + α + 3α² − α³)/4) needs four conversions for each α with α³ + α² + 7α − 1 < 0 [Lean `needs_four`], and V5(α) = (8, 3α² − 2α + 7, 4α + 4, 3 + 5α − 16α² + 3α³ − 3α⁴, 2 − 2α) needs five for each α with 3α³ − 3α² + 17α − 1 < 0 [Lean `needs_five`]. With the earlier results, the exact two-agent worst case is 4 for α ∈ [α₄, α₃), 3 for α ∈ [α₃, t) and 2 for α ∈ [t, 1/2) [Lean `worst_case4`, stated through the signs of the three cubics; translating to intervals is written], and at least 5 for α < α₄ [Lean `threshold4`]. Below α₄ the exact value is open: it lies between max(5, m(α)) and ⌈(1 + α)/(2α)⌉ ≥ 9, where m(α) is the count from the paper's Theorem 10 construction. Already in the paper (from that construction at n = 2, not stated there): the lower bounds 3 on [α₃, 1/5), 4 below 0.0873780 and 5 below 0.0375801. New here: the upper bounds 3 on [α₃, 1/5) and 4 on [α₄, α₃), the lower bounds 4 on [0.0873780, α₃) and 5 on [0.0375801, α₄), and the thresholds α₃ and α₄. Both proofs reduce to one valuation by cut and choose and then shrink the instance: merge the smallest good into the largest when it is small enough, and set aside a signed set of goods whose signed sum is small, found by the subset-sum pigeonhole (with cancellation of the common part) as used by alvinhhh/solved-conjectures for its asymptotic two-agent bound (commit 298708375, prose read; no code used), for seven or more goods (three conversions) and nine or more goods (four conversions). What remains are finite base cases, four to six goods for three conversions and five to eight goods for four, closed by case splits that a computer search found and Lean checks exactly; the cubics enter only in the tight cases with four goods (three conversions) and five goods (four conversions), which have short certificates. The arguments and their Lean proofs are by Claude Opus 5.5 and were checked by separate Claude Opus 5.5 agents; no human has checked them, and the 86 non-tight base-case leaves for four conversions have no human-readable account (they are checked by Lean). A removed Zenodo deposit by Zixuan He (10.5281/zenodo.25362970, December 18, 2026) claims a finite LP procedure for the exact two-agent count and states no value; we could not read it.

**Two conversions, 1/5 ≤ α < 1/2** (the folder's earlier result, contained in `worst_case4`):

- **The threshold for two conversions** [Lean `threshold`]. For 0 < α ≤ 1, every two-agent instance (any number of goods, any nonnegative additive valuations) has an envy-free allocation converting at most two goods if and only if α³ + α² + 3α − 1 ≥ 0. Equivalently α ≥ t, where t ≈ 0.2955977 is the unique real root of t³ + t² + 3t − 1 = 0, because the cubic is increasing [written; the cubic is negative at 0.2955977 and positive at 0.2955978]. Lean has the existence of a root with 0 < t < 1/3 (`root_exists`), not its uniqueness or its decimal value.
- **The lower bound** [Lean `needs_three`]. For α < t, the instance with identical values (1 − t, 2t, t + t²) needs three conversions.
- **The upper bound 3 for α ≥ 1/5** [Lean `three_conv`; the paper's Proposition 5 for K = 3, formalized as `prop5`]. For α ≥ 1/5, three conversions always suffice (extended down to α₃ by `three_suffice_small` above). `prop5` proves Proposition 5 for every α > 0; the paper states 0 < α ≤ 1, and α > 1 (where K = 1) is an extension. The polynomial-time part of Proposition 5 is not formalized.
- **The value 2 is attained** [Lean `needs_two`]. The instance (1, 1/2) needs two conversions for every 0 < α < 1/2.
- **Hence** the exact two-agent worst case is 4 for α ∈ [α₄, α₃) and 3 for α ∈ [α₃, t) [Lean `worst_case4`; on [1/5, t) also `worst_case_three`] and 2 for α ∈ [t, 1/3) [Lean `two_suffice` with `needs_two`, stated for α³ + α² + 3α − 1 ≥ 0], all contained in `worst_case4`, which states them through the signs of the three cubics; that these signs mean the intervals is written. The theorem `exact_three` states the part on [1/5, 1] apart from the "at least 2" part. On [1/3, 1/2) the value 2 is the paper's own tightness result, which `worst_case_exact` and `worst_case4` restate.
- **What is new and what is not.** The construction in the proof of the paper's Theorem 10 (Appendix B.4) at n = 2, where m(α) is the largest positive integer with ((1 + α)/2)^m > α, needs m(α) conversions: m = 3 on [0.0873780, √5 − 2), so on all of [α₃, 1/5) and [1/5, √5 − 2), m = 2 at α = √5 − 2, m ≥ 4 below 0.0873780 and m ≥ 5 below 0.0375801. With Proposition 5 this already gives the value 3 on [1/5, √5 − 2). The paper does not draw these consequences. The parts for which we found no earlier record are the upper bound 2 on [t, 1/3), the upper bounds 3 on [α₃, 1/5) and 4 on [α₄, α₃), the lower bounds 3 on [√5 − 2, t), 4 on [0.0873780, α₃) and 5 on [0.0375801, α₄), and the thresholds t, α₃ and α₄ (see [Prior work](#prior-work)). This determines the exact value on [α₄, 1/3), part of the question the paper leaves open ("Even for two agents, the exact bound remains open when α < 1/3"). For α < α₄ the question remains open: the worst case lies between max(5, m(α)) and ⌈(1 + α)/(2α)⌉ ≥ 9.
- **At α = t two conversions suffice.** At α = t the witness ties and two conversions work; by `two_suffice`, no instance needs three conversions when the cubic is ≥ 0, that is, at any α ≥ t [written]. The set of α at which two conversions do not always suffice is (0, t), open at t.

The argument was found and formalized by Claude Opus 5.5 and reviewed by separate Claude Opus 5.5 agents; no human has checked it.

## The proof

The argument below is for two conversions, and the Lean proof follows it step for step; three and four conversions are outlined at the end of this section. Throughout, 0 < α ≤ 1 and c(x) = x³ + x² + 3x − 1. Since c′(x) = 3x² + 2x + 3 > 0, c is increasing; c(0) = −1 < 0 < c(1/3) = 1/27, so its real root t lies in (0, 1/3), and numerically 0.295 < t < 0.2956.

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

**The earlier headline** (`worst_case_exact`). For "→": K ≤ 1 contradicts `needs_two`, and K = 2 gives the cubic by `threshold`. For "←": `three_conv` or `two_suffice`, then monotonicity in K.

**Three and four conversions** (`threshold3`, `threshold4`). The outline is in the paragraph "Three and four conversions, small α" above and in the section comments of `ConvertibleGoods/SmallAlpha.lean` and `ConvertibleGoods/FourConversions.lean`. The induction carries a stronger statement: at most three (four) conversions and, in addition, converted value at least 3/4 (1/2) of the largest value, which survives merging the smallest good into the largest and setting aside a small signed set. For three conversions the pigeonhole runs over the 64 subset sums of six goods once there are seven or more goods, and the base cases have 4, 5 and 6 goods. For four conversions it runs over the 512 subset sums of nine goods once there are ten or more; nine goods are reduced by dropping two goods that differ by little or by a pigeonhole over the 256 subset sums of the eight non-maximal goods; the base cases have 5 to 8 goods. Each lower bound is a case check over all converted sets of the allowed size and all sign patterns of V4(α) or V5(α), through the identical-valuation criterion (★) (`ef_identical`). This part was checked by hand only in part: the K = 3 review derived every step except the six-good base case, and the K = 4 review checked the invariant, the merge condition, both pigeonhole steps, the two tight five-good certificates and one of the 86 non-tight base-case leaves; the other 85 leaves rest on Lean.

**The headline** (`worst_case4`). For "→": K ≥ 4, or else `threshold3` gives α³ + α² + 7α − 1 ≥ 0 and `worst_case_small` gives the rest. For "←": `four_suffice_small`, `three_suffice_small` or `two_suffice`, then monotonicity in K.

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

**The headline** (`ConvertibleGoods/FourConversions.lean`):

```lean
theorem worst_case4 (α : ℝ) (h0 : 0 < α) (h2 : α < 1 / 2) (hc : 0 ≤ 3 * α ^ 3 - 3 * α ^ 2 + 17 * α - 1) (K : ℕ) :
    (∀ (m : ℕ) (V : Bool → Fin m → ℝ), (∀ i g, 0 ≤ V i g) →
      ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
        (Finset.univ.filter (fun g => d g = true)).card ≤ K ∧ EF α V d o p)
    ↔ (4 ≤ K ∨ (3 ≤ K ∧ 0 ≤ α ^ 3 + α ^ 2 + 7 * α - 1) ∨ (2 ≤ K ∧ 0 ≤ α ^ 3 + α ^ 2 + 3 * α - 1))
```

**The other main theorems**, abridged; "always suffice" means the left side above with the bound shown:

- `threshold4` (0 < α): at most 4 conversions always suffice ↔ 0 ≤ 3α³ − 3α² + 17α − 1. `four_suffice_small` (0 < α and the cubic nonnegative): for any m and V ≥ 0, an envy-free allocation with at most 4 conversions exists. `needs_five` (0 < α and 3α³ − 3α² + 17α − 1 < 0): every d, o and p ∈ [0, 1]⁵ with at most 4 conversions fails `EF α (V5 α)`. `core4` is the identical-valuation core.
- `threshold3` (0 < α): at most 3 conversions always suffice ↔ 0 ≤ α³ + α² + 7α − 1. `three_suffice_small` and `needs_four` (for `V4 α`) are its two halves, and `core3` its identical-valuation core. `cut_choose` lifts an identical-valuation split with at most K conversions to any instance; `ef_identical` is the forward direction of (★). `worst_case_small` (0 < α < 1/2, α³ + α² + 7α − 1 ≥ 0): K conversions always suffice ↔ 3 ≤ K, or 2 ≤ K and 0 ≤ α³ + α² + 3α − 1.
- `worst_case_exact` (`ConvertibleGoods/Headline.lean`; 1/5 ≤ α < 1/2): K conversions always suffice ↔ 3 ≤ K, or 2 ≤ K and 0 ≤ α³ + α² + 3α − 1.
- `threshold` (0 < α ≤ 1): at most 2 conversions always suffice ↔ 0 ≤ α³ + α² + 3α − 1.
- `two_suffice`: for any m and V ≥ 0, if 0 < α ≤ 1 and the cubic is nonnegative, there are d, o and p ∈ [0, 1]^m with at most 2 conversions and `EF α V d o p`.
- `needs_three` (t a root of the cubic with 0 < t < 1/3, and 0 < α < t): every d, o and p ∈ [0, 1]³ with at most 2 conversions fails `EF α (Vt t)`, where `Vt t` gives both agents the values (1 − t, 2t, t + t²). `three_suffice`: converting all three and halving each is envy-free. `root_exists`: the cubic has a root t with 0 < t < 1/3.
- `needs_two` (0 < α < 1/2): the instance (1, 1/2) has no envy-free allocation with at most 1 conversion.
- `prop5` (0 < α): for any m and V ≥ 0, some envy-free allocation has `(#conversions : ℤ) ≤ ⌈(1 + α)/(2α)⌉`. `k_suffice`: the same with at most K conversions whenever α(2K − 1) ≥ 1; `coreK` is its identical-valuation core. `three_conv` (1/5 ≤ α): at most 3 conversions always suffice. `three_conv_via_ceiling` derives the same for 1/5 ≤ α < 1/3 from `prop5` and `bound_eq_three` (⌈(1 + α)/(2α)⌉ = 3 there).
- `worst_case_three` (t a root with 0 < t < 1/3, and 1/5 ≤ α < t): at most 3 conversions always suffice, and `Vt t` is nonnegative and needs 3. `exact_three` (1/5 ≤ α ≤ 1): at most 3 always suffice, and "at most 2 do not always suffice" ↔ α³ + α² + 3α − 1 < 0.

**Modules.** `Model` (the definitions), `Core` (`Good` and `core`, the identical-valuation induction), `Threshold` (`two_suffice`, `Vt`, `needs_three`, `three_suffice`, `root_exists`, `threshold`, `needs_two`, `bound_eq_three`), `Prop5` (`coreK`, `k_suffice`, `prop5`, `three_conv`, `three_conv_via_ceiling`), `Headline` (`worst_case_three`, `exact_three`, `worst_case_exact`), `SmallAlpha` (`core3`, `cut_choose`, `three_suffice_small`, `ef_identical`, `V4`, `needs_four`, `threshold3`, `worst_case_small`), `FourConversions` (`core4`, `four_suffice_small`, `V5`, `needs_five`, `threshold4`, `worst_case4`), `FirstInstance` (below) and `Audit`. The proof text of `Model` through `Headline` is that of the single file compiled in run 50539523072, split at its section boundaries with the namespace renamed; a script checked that its nonblank lines appear unchanged and in order (890 by an independent recount), except that `end PropFive` now comes before `Headline`, which does not use that section's variable. `SmallAlpha` and `FourConversions` are the two sections that the single file compiled in run 50569583528 adds after that text (the first of them already compiled in run 50550996957, whose file is byte for byte the first 1,775 lines of the later one), with the namespace renamed and two sentences of their section comments, which named working files, shortened to "Added December 19, 2026."; a script checked that, outside the module headers and apart from those two lines, all 3,520 nonblank lines of `Model` through `FourConversions` appear unchanged and in order in that file (again with `end PropFive` moved).

**The first instance** (`ConvertibleGoods/FirstInstance.lean`, namespace `ConvertibleInterval`). The earliest result of this folder, kept as compiled in run 50530800746 apart from its header comment: the same model written for three goods, and the identical-valuation instance (1, 83/100, 107/200), which needs three conversions for every 0 < α < 107/366 ≈ 0.2923 (`needs_three`), with `three_suffice` and `bound_eq_three`. 107/366 is that instance's breakpoint, not a limit; `Vt t` supersedes it.

No `native_decide`, `sorry` or new axiom is used; `ConvertibleGoods/Audit.lean` fails the build otherwise. Its output on GitHub Actions (December 20, 2026, UTC), compiling the nine modules concatenated as one file in the repository's Lean sandbox (Lean and Mathlib v4.36.0), run 50574053776:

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
ConvertibleGoods.cut_choose depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.ef_identical depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.core3 depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.three_suffice_small depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.needs_four depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.threshold3 depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.worst_case_small depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.core4 depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.four_suffice_small depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.needs_five depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.threshold4 depends on: [propext, Classical.choice, Quot.sound]
ConvertibleGoods.worst_case4 depends on: [propext, Classical.choice, Quot.sound]
ConvertibleInterval.bound_eq_three depends on: [propext, Classical.choice, Quot.sound]
ConvertibleInterval.needs_three depends on: [propext, Classical.choice, Quot.sound]
ConvertibleInterval.three_suffice depends on: [propext, Classical.choice, Quot.sound]
[exit 0]
```

**Planted defects.** Each altered copy changes the statement of one main theorem or lemma, and each altered statement is false, except two rows: the `sorry` row replaces one proof by `sorry`, as a control of the audit, and the `needs_five` via `V5` row changes the definition of the instance to an earlier, wrong form. All failed to compile (exit 1), as they should. The first sixteen rows and the K = 3 and K = 4 rows were compiled against the single files the package was split from, whose proof text is unchanged here; the `sorry` control and the last row against the package's own single-file equivalent. The K = 3 rows changed one statement line of the run-50550996957 file each; the K = 4 rows changed one statement of a file that differs from the run-50569583528 file only in a comment, cut after the target theorem. In the table, p₃ = α³ + α² + 7α − 1 and p₄ = 3α³ − 3α² + 17α − 1.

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
| `core3` | 0 ≤ p₃ + 1/1000 | V4(α) for α just below α₃ | 50551453282 |
| `three_suffice_small` | 0 ≤ p₃ + 1/1000 | the same | 50551458065 |
| `needs_four` | p₃ ≤ 0 | at α = α₃ three conversions suffice | 50551462826 |
| `threshold3` | ↔ 0 < p₃ | fails at α = α₃ | 50551467736 |
| `worst_case_small` | 0 ≤ p₃ + 1/1000 | K = 3 fails just below α₃ | 50551472558 |
| `cut_choose` | at most K − 1 | one good worth 1 to both, K = 1, α = 1 | 50551477579 |
| `ef_identical` | α/2 in place of α | goods (1, α), the first converted with share 0 | 50551482516 |
| `quartic_contra` (a lemma) | 0 ≤ p₃ + 1/1000 | the tight system is feasible just below α₃ | 50552179539 |
| `core4` | 0 ≤ p₄ + 1/1000 | lists just below α₄ (the extremal list) | 50568168492 |
| `four_suffice_small` | 0 ≤ p₄ + 1/1000 | V5(α) just below α₄ | 50568176053 |
| `needs_five` | p₄ ≤ 0 | at α = α₄ four conversions suffice | 50568183298 |
| `threshold4` | ↔ 0 < p₄ | fails at α = α₄ | 50568190026 |
| `worst_case4` | 0 ≤ p₄ + 1/1000 | K = 4 fails just below α₄ | 50568191307 |
| `quintic_contra` (a lemma) | 0 ≤ p₄ + 1/1000 | the five failing patterns are feasible just below α₄ | 50568195744 |
| `quintic_contra2` (a lemma) | 0 ≤ p₄ + 1/1000 | that leaf is feasible at α = 0.0594 | 50568207177 |
| `needs_five` via `V5` | fourth value α² + 4α + 3 (without −α·p₄) | D = {c} works with equality at every α | 50568213349 |
| `threshold4`, in the package | ↔ 0 < p₄ | fails at α = α₄ | 50574083834 |

The `two_suffice`, `root_exists`, `k_suffice` and `three_conv` statement defects fail only where the changed hypothesis or bound is used, so they are shallow failures; that the altered statements are false is argued in the table, not proved in Lean. Of the K = 3 and K = 4 rows, `ef_identical`, `quartic_contra`, `quintic_contra`, `quintic_contra2` and the `V5` row fail substantively (a `linarith` or `nlinarith` step fails); the others, including the package row, fail with type mismatches where the changed hypothesis or bound is used (for the package row: at `lt16`, `needs_five` and `four_suffice_small` inside `threshold4` only, and the audit then reports `sorryAx` for `threshold4` alone; the other 30 audited theorems keep the standard axioms). The first instance's controls (`needs_three` with α < 3/10, `bound_eq_three` with α ≤ 1/3, `three_suffice` with split 1/3) failed in runs 50530035992, 50530787700 and 50530787752.

**Lake build.** The package's own Lake build, with the repository's other Lean, passed in `lean.yml` run 50551151252 (December 19, 2026), its audit printing `[propext, Classical.choice, Quot.sound]` for all 19 audited theorems. That run predates `SmallAlpha` and `FourConversions`: the extended package has so far been compiled only as the single concatenated file above, not by its own Lake build.

**Other compiles.** The threshold file was first compiled in run 50535529336 and recompiled independently by the reviewer in run 50537244074. The single file with Proposition 5 and the headline compiled in run 50539523072. The single file with three conversions added compiled in run 50550996957 and was recompiled by its reviewer in run 50554732377; the single file with four conversions added compiled in run 50569583528 and was recompiled by its reviewer in run 50571114018. All exited 0 with the standard axioms only.

**Reproduce.** From the repository's `lean/` directory, run `lake exe cache get`, then `lake build convertible_goods/ConvertibleGoods`. Never run `lake update`.

## Computations

These are checks, not proofs. All ran on this repository's GitHub Actions sandboxes, in exact rational arithmetic, with code written from the paper's definitions. This folder has no check script, so none of them is re-derived in CI: they are recorded runs, listed with their run ids.

- **The witness, exactly** (sandbox run 50537439018, by the reviewer). In exact arithmetic in Q(t), every split with at most two conversions needs α ≥ t, and exactly six splits are feasible at α = t: D = {1 − t} and D = {t + t²}, each with both sign patterns on the rest, and D = {1 − t, 2t} with the third good on either side. At α = 1/1000, 1/10, 1/5, 1/4, 2955/10000 and just below t, two conversions fail and three work.
- **A search for a counterexample to the upper bound** (search run 50537473957, by the reviewer). At α = 739/2500 = 0.2956, just above t, none of 538,914 random instances with at most 7 goods (six families, valuations not necessarily identical) needed 3 conversions. As a control, at α = 591/2000 = 0.2955, just below t, 12,226 of 159,575 instances needed 3. This is a search that found no counterexample among the instances tried, not evidence of a proof, and it did not exercise the five-good case of the proof.
- **The paper's Theorem 10 construction at n = 2** (sandbox run 50537836971, by the reviewer). Its instance needs exactly m(α) conversions: 3 at α = 9/100, 1/10, 3/20, 1/5, 11/50 and 2360/10000; 2 at α = 2361/10000 and above; 4 at α = 1/20 and 2/25.
- **Three conversions, the instance V4(α), exactly** (sandbox run 50553702090, by the K = 3 reviewer). By Sturm counting in exact arithmetic, every converted set with at most three goods and every sign pattern fails on all of (0, α₃) for V4(α), an independent computer-algebra check of what `needs_four` states; at exact rationals just above α₃, one conversion suffices for V4(α). The same run confirms α₃ = ψ⁻⁷ to 30 digits and the root 0.0873780 of (1 + x)⁴ = 16x.
- **Three conversions, a search for a counterexample** (search run 50553796458, by the K = 3 reviewer). At α = 0.1397, just above α₃, none of 19,725,335 random identical-valuation families with 4 to 9 goods and none of 676,537 random instances with at most 6 goods and valuations not necessarily identical needed more than 3 conversions; at 0.1396, just below α₃, 173,857 of 5,488,139 families and 1,601 of 331,960 instances did, the failing families all near V4. A hill-climb never exceeded α₃. This is a search, not a proof.
- **Four conversions, the instance V5(α) and a search** (search run 50571603603, by the K = 4 reviewer). From the model's definitions in exact rationals, V5(α) needs five conversions at nine rationals in (0, α₄), the closest 0.059409374, and one suffices at 0.0594094; by Sturm counting, all 121 converted-set and sign patterns with at most four goods fail on all of (0, α₄), and the same test flags the two earlier, wrong forms of the fourth value. At α = 0.0594094, none of 12,295,741 random identical-valuation families with 5 to 10 goods and none of 253,221 random instances with at most 7 goods and valuations not necessarily identical needed more than 4 conversions; at 0.0594, 187,380 of 3,142,036 families and 5,454 of 78,757 instances did, the failing families all near V5. A hill-climb never exceeded α₄; the strengthened invariant of the proof held on 5.12 million random merge-irreducible lists of 5 to 8 goods at 0.0594094. This is a search, not a proof, and it is the only check of the 85 non-tight base-case leaves besides Lean.
- **The algorithm of the proof** (search run 50533946035, by the author). The constructive algorithm, run on 2,100 random instances with up to 11 goods at seven rates with nonnegative cubic, always produced an envy-free allocation with at most two conversions, rechecked from the definition; an independent brute force agreed on the 1,811 instances with at most 9 goods.

## What is not claimed

- **Not the whole question.** The paper asks for the exact two-agent bound for all α < 1/3. This folder determines it on [α₄, 1/3) only, α₄ ≈ 0.0594; α < α₄ remains open (at least 5 there, by `threshold4`). The value α₅ ≈ 0.0277464 from a computation for five conversions is unreviewed and unproved, and is not claimed.
- **Not new on [1/5, √5 − 2), and some lower bounds are not new.** On [1/5, √5 − 2) the value 3 follows from the construction in the proof of the paper's Theorem 10 at n = 2 together with Proposition 5. The same construction already gives the lower bounds 3 on [α₃, 1/5), 4 below 0.0873780 and 5 below 0.0375801.
- **Proposition 5 is the paper's.** Lean formalizes its existence statement, not the polynomial-time algorithm.
- **t, α₃ and α₄ are not in Lean as numbers.** "Iff α ≥ t", "iff α ≥ α₃", "iff α ≥ α₄", the uniqueness of the roots, their decimals and α₃ = ψ⁻⁷ are written; Lean states every condition as the sign of a cubic.
- **Not human-readable in full.** The base cases for three and four conversions are case splits that a computer search found and Lean checks exactly; the 86 non-tight base-case leaves for four conversions have no human-readable account.
- **Not refereed.** No human has checked the argument or the formal statements. The statement of `worst_case_exact` was added after the statement review, in the form that review recommended, and was then reviewed on its own by a separate Claude Opus 5.5 agent (statement and packaging only, not the proofs; instantiation check run 50544869206). The reviewer checked the proofs of the threshold and of Proposition 5 by hand; the Lean proofs of the Proposition 5 part rest on Lean alone. The three- and four-conversion results were each reviewed by a separate Claude Opus 5.5 agent (statements, a hand check, a recompile, exact rechecks and a novelty search): the K = 3 review derived every step by hand except the six-good base case, and the K = 4 review checked the reduction, both pigeonhole steps, the two tight five-good certificates and one of the 86 non-tight leaves by hand, leaving 85 leaves to Lean and a randomized check. Neither review covered the packaging into these modules.

## Prior work

Checked on December 19, 2026, in two separate passes (DataCite, OpenAlex, Semantic Scholar where it answered, GitHub code, repository and issue search, alphaXiv and web search). For α₃ and α₄ the checks were lighter, by the two reviewers on the same day: GitHub code search for the decimals and the cubics, DataCite and alphaXiv for α₃, and the paper; they found no source giving either threshold, either cubic or V4 or V5. GitHub code search indexes default branches only and matches loosely, so this is weak evidence of absence.

- **The source paper.** Luan, Li and Bei prove Proposition 5, its tightness on [1/3, 1], and Theorem 10. The value 3 on [1/5, √5 − 2) is an unstated consequence of the construction in the proof of their Theorem 10 (Appendix B.4) at n = 2 together with Proposition 5, and so are the lower bounds 4 below 0.0873780 and 5 below 0.0375801 (the roots of ((1 + α)/2)^m = α for m = 4 and 5). Nothing in the paper gives an upper bound 4 below 1/7, where Proposition 5 gives 4 on [1/7, 1/5). arXiv lists one version (v1), and no citing work was found.
- **Zixuan He, *Envy-free division with costly conversion — a two-agent formula and optimisation hardness*, Zenodo, [doi:10.5281/zenodo.25362970](https://doi.org/10.5281/zenodo.25362970) (December 18, 2026).** An earlier public claim on exactly this question, which cannot be checked: Zenodo removed the record the same day, and no copy of the full text was found. The abstract, which survives in the DataCite record, says that "The exact number follows from finitely many linear programmes", gives a per-α decision procedure K₂(α) = 1 + Σ b_k, and claims a reduction to identical valuations. It states no value, interval, threshold or instance, and it may or may not contain t, α₃ or α₄. We do not claim to be the first to address the question.
- **[alvinhhh/solved-conjectures](https://github.com/alvinhhh/solved-conjectures), `results/convertible-goods`** (December 15, 2026). Its prose claims the small-α growth of the two-agent count, F₂(α) = log₂(1/α) + O(log(log₂(1/α) + 2)), and leaves "the exact two-agent count below α=1/3" outside its claim. Its upper bound does not reach 3 anywhere in [1/5, 0.3); at α ≈ 0.14 it gives 6 and it states no threshold. The proofs for three and four conversions use the subset-sum pigeonhole with cancellation of the common part as used by its two-agent paragraph (commit 298708375, prose read; the repository has no license, and none of its code was read or used). The device itself is classical.
- **Sellable goods.** With identical valuations the convertible model coincides with selling at value αv, as the paper notes. Karp, Kazachkov and Procaccia (AAAI 2014, [doi:10.1609/aaai.v28i1.8815](https://doi.org/10.1609/aaai.v28i1.8815)), Bilò, Markakis and Vinci (ESA 2024, [doi:10.4230/LIPIcs.ESA.2024.26](https://doi.org/10.4230/LIPIcs.ESA.2024.26)) and Feige and Gafni ([arXiv:2608.24600](https://arxiv.org/abs/2608.24600)) study welfare, the price of envy-freeness, complexity and maximin shares; none of the parts read gives a worst-case number of sold goods for exact envy-freeness as a function of the loss factor.
- **The constant itself is not new.** For 0 < α < 1, α³ + α² + 3α − 1 ≥ 0 iff (1 + α²)² ≤ 4α, since (1 + α²)² − 4α = (α − 1)(α³ + α² + 3α − 1). The same root, up to taking its reciprocal, appears outside fair division, for example in Biot's surface-instability condition for a compressed neo-Hookean half-space. No occurrence in fair division was found.

## Credit

The model, Proposition 5, Theorem 10 and the question are due to Rong Luan, Minming Li and Xiaohui Bei. Claude Opus 5.5 (Anthropic) found the instances, the threshold t, the proofs and the Lean, on December 19, 2026: first the instance (1, 83/100, 107/200), then the tuned witness and the cubic, then the matching upper bound, Proposition 5 in Lean and the headline for 1/5 ≤ α < 1/2; then the thresholds α₃ and α₄, the instances V4(α) and V5(α), the proofs for three and four conversions and their Lean, using the subset-sum pigeonhole as used by alvinhhh/solved-conjectures. Separate Claude Opus 5.5 agents reviewed the statements against the paper, checked the proofs by hand and ran the computations and the two prior-work passes. No human has checked it. Not refereed.
