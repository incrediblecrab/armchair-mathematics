# No deterministic interval learner is both worst-case optimal and as good on average as the natural learner (m = 24)

**Witness:** m = 24: the natural learner averages 62525381384/20145286161 ≈ 3.10372 mistakes on a random stream, below 2506417370713/805811446440 ≈ 3.11043, the least average of any deterministic learner that never exceeds Ldim = 7 mistakes. (Lean proves the strict inequality between the two learners' averages, with the natural learner's average at most the first value, every qualifying learner's at least the second, and Ldim(Int₂₄) ≤ 7; that both values are attained exactly, and that Ldim(Int₂₄) = 7, are [computation].) Lean-validated on GitHub Actions (`lean.yml` on main, run 46967257348) for deterministic learners; the extension to randomising learners whose bound holds surely is a written argument.

**In plain words:** A learner sees the points 1, …, m one at a time and must guess, for each, whether it lies in a hidden interval; after each guess it is told the answer. The best possible guarantee against an adversary is a known number of mistakes, Ldim(Int_m). A simple "wait for a positive, then binary-search both ends" learner sometimes needs one more mistake than that in the worst case, but on random targets in random order it makes fewer mistakes on average. A recent paper asked for a learner that has both: the best worst-case guarantee and an average no worse than the simple learner's. For m = 24 no such deterministic learner exists, proved in Lean (m = 25 and 26 by exact computation). At m = 24, every deterministic learner that keeps the worst-case guarantee averages at least about 3.11043 mistakes, while the simple learner averages about 3.10372. Both decimals are rounded; the exact values are the fractions in the witness line.

## The statement

From Miit Daga and Swarna Priya Ramu, *How many mistakes does it take to learn an interval? Exact Littlestone dimensions of intervals and their unions*, [arXiv:2611.28727v1](https://arxiv.org/abs/2611.28727v1), quoted from the rendered pages.

Page 31, Section 11.1, problem (4): "For every m, find a learner for Int_m that makes at most Ldim(Int_m) mistakes against every adversary and, on a uniformly random target presented in uniformly random order, no more mistakes on average than the natural learner. Where N(m) = Ldim(Int_m) the natural learner itself qualifies, so the question concerns the remaining m."

The definitions are as follows.

- **The class.** Page 2: "Int_m = {∅} ∪ {{a, a + 1, …, b} : 1 ≤ a ≤ b ≤ m}."
- **The game and Ldim.** Page 9, Section 3: "We assume that the adversary never presents a point twice". Ldim is given by Fact 7, "Ldim(H) ≥ d + 1 if and only if there is a point x ∈ X with H⁰ₓ, H¹ₓ ≠ ∅ and Ldim(H⁰ₓ) ≥ d, Ldim(H¹ₓ) ≥ d", with Ldim(H) = 0 when |H| = 1. Littlestone's theorem, cited on page 1, says Ldim is the optimal mistake bound.
- **The random streams.** Page 21: "In Table 4 the target is drawn uniformly from Int_m, including the empty interval, and the points of [m] arrive in uniformly random order".
- **The natural learner.** Page 21: "The natural learner predicts 0 until the first positive example. After it, the learner predicts 1 between the smallest and the largest positive seen and 0 where no remaining interval reaches; on either side of the positives it predicts 1 exactly when more than half of the remaining candidates for that endpoint put the point inside the interval."
- **N(m).** Page 20, Remark 25: N(m) is the number of mistakes the natural learner can be forced into, and "Ldim(Int_m) ≤ N(m) ≤ Ldim(Int_m) + 1".

## The result

At m = 24, Ldim(Int₂₄) = 7 and N(24) = 8.

- The natural learner averages exactly **62525381384/20145286161 ≈ 3.103723** mistakes on random streams [computation]; Lean proves that it averages at most this.
- Every deterministic learner that never makes more than 7 mistakes averages at least **2506417370713/805811446440 ≈ 3.110427** [Lean]. This minimum is attained [computation].
- The difference is 5402115353/805811446440 ≈ 0.006704 > 0.

So no deterministic learner meets both requirements at m = 24, and problem (4), which asks for one "for every m", has a negative answer for deterministic learners (and randomising learners whose bound holds surely), proved in Lean for deterministic learners at m = 24. The same holds at m = 25 and m = 26 by computation. Of the m ≤ 30 with N(m) > Ldim(Int_m), those are the only failures: at m = 3, 5, 7, 8, 11, 12, 15–18 and 23 some learner meets both requirements, at m = 12 only barely.

The paper already reports, by simulation, that one learner with the worst-case guarantee is worse on average. Its Table 4 (page 21) compares the optimal learner of Section 8.1 with the natural learner on sampled random streams at m = 15, 63, 255, 1023 and 4095 (from 5000 trials at m = 15 down to 300 at m = 4095), and the natural learner has the smaller mean at every size; Figure 6 on the same page plots the same comparison for m = 2^t − 1, 3 ≤ t ≤ 13. That concerns one particular learner, and 24 is not among those sizes. What this folder adds to Table 4 is the exact statement that at m = 24 every deterministic learner with at most Ldim(Int₂₄) = 7 mistakes averages more than the natural learner. At m = 15, by contrast, the computation finds a deterministic learner that meets both requirements, so the Section 8.1 learner's higher mean there is not forced.

The means in the table are rounded to six decimal places.

| m | Ldim | N(m) | natural mean | least mean with ≤ Ldim mistakes | a learner qualifies? |
|---|---|---|---|---|---|
| 12 | 5 | 6 | 2.498957 | 2.498956 (smaller by exactly 1/1094940) | yes |
| 24 | 7 | 8 | 3.103723 | 3.110427 | **no** |
| 25 | 7 | 8 | 3.140192 | 3.153139 | **no** |
| 26 | 7 | 8 | 3.175322 | 3.195120 | **no** |

## Why the computed minimum is the right quantity

**[written]** The minimum is taken over every learner that meets the worst-case bound, for three reasons.

1. **The bound in terms of Ldim.** A deterministic learner makes at most b mistakes against every adversary if and only if, after every history, the Ldim of the targets still consistent is at most b minus the mistakes made so far.
   - If some history breaks this, the adversary can play that history and then force the excess.
   - Conversely, by Fact 7, whenever Ldim of the consistent targets is at most b′, every point x has a label whose branch has Ldim at most b′ − 1. Predicting the other label keeps the condition after either answer.
2. **Random streams reach every history.** Every history the adversary could play (distinct points, labels consistent with some target) has positive probability on a random stream. So the learners meeting the bound are exactly those that make a feasible choice at every reachable history.
   - The conditional distribution of the rest of the stream depends only on the targets still consistent and the points not yet seen. Up to relabelling, these are described by the gap lengths before the first positive, and by the numbers of uncertain points on each side after it. Known points cost nothing.
   - So backward dynamic programming over these states, choosing at each state and point the feasible prediction with the smaller expected cost, gives the exact minimum over all deterministic learners that meet the bound.
3. **Randomising does not help, if the bound must hold surely.** Suppose a randomising learner makes more than Ldim mistakes with probability 0 against every adversary. Then every prediction it makes with positive probability is feasible. At each step its expected cost is an average over feasible predictions, so by backward induction its mean is at least the minimum above.

## How it was checked

`src/final_check.py` uses only the Python standard library and exact fractions. Every comparison is between exact fractions; the m = 12 margin is 1/1094940.

- **Method 1.** Rational backward dynamic programming on the states above, with Ldim by the recursion of Fact 7.
- **Method 2.** The same quantities as integer totals over all (target, order) pairs, written separately. After the first positive, Ldim is taken from the paper's Lemmas 8, 9 and 12 as λ(k_L + 1) + λ(k_R + 1), where λ(x) = ⌊lg x⌋.
- **Method 3, for m ≤ 7.** A literal brute force: explicit targets, explicit version spaces, every target with every order for the natural learner, and an explicit-state minimisation for the constrained learner. It matches both methods. The range includes m = 3, 5 and 7, where the constraint binds.
- **Anchors from the paper.**
  - Ldim equals Theorem 1's formula max{d : P(d) ≤ m + 1} for every m ≤ 30.
  - The natural learner's worst case equals 1 + max_x λ(x) + λ(m − x + 1), the adversary described in Remark 25, for m ≤ 30.
  - N(m) = Ldim + 1 exactly at 3, 5, 7, 8, 11, 12, 15–18 and 23–26, consistent with Remark 25's list "3, 5, 7, 8, 11, 12, 15, 16, …".
  - As a statistical anchor, Table 4 reports a natural-learner mean of 2.67 (population standard deviation 1.04, 5000 trials) at m = 15. The exact value is about 2.690751, within three standard errors.
- **Planted defects.**
  - Reversing the natural learner's majority rule changes its mean.
  - With a budget of 6 < Ldim at m = 24, no learner is feasible.
  - With a budget of 8, the natural learner is allowed again and the minimum drops below its mean.

Gate output on GitHub Actions (December 2, 2026): 16 of 16 checks passed.

## Randomised variants (posed here, not in the paper)

Problem (4) is stated with Ldim(Int_m), for learners that make mistakes. Section 9 of the paper (pages 21–22) also treats randomised learners: "A randomised learner may predict a probability p ∈ [0,1] of the label 1 and pays |p − y| in expectation", and the optimal expected number of mistakes of a randomised learner in the realisable setting is the randomised Littlestone dimension RL(H). The authors evaluate RL(Int_m) exactly for m ≤ 70 (page 23: "We evaluated (2) exactly, in rational arithmetic, for m ≤ 70"), and page 25 says "The identity RL(Int_m) = R(m + 1) was verified exactly, in rational arithmetic, for every m ≤ 70", where R(1) = 0 and R(ℓ) = 1 − 2^(1−ℓ) + ½(R(⌊ℓ/2⌋) + R(⌈ℓ/2⌉)) (page 23). The paper does not ask about the mean of a randomised learner on random streams. The two questions below are ours, and neither is problem (4) as printed.

In both, a randomised learner maps the labelled history and the next point to a prediction p ∈ [0, 1]. Its worst case is the largest total of |p − y| over targets in Int_m and duplicate-free orders of the points; since p depends only on the history, an adaptive adversary adds nothing. Its mean is the average of that total over a uniform target in Int_m, empty interval included, and a uniform order, and it is compared with the mean of the deterministic natural learner, as in problem (4).

### (a) The RL-optimal analogue: no for every 3 ≤ m ≤ 24

A randomised analogue, posed here and not in the paper: can a learner whose worst-case expected loss is RL(Int_m), in Section 9's |p − y| model, have a mean on random streams at most the natural learner's? Yes at m = 1, 2, with equality [computation], and no for every 3 ≤ m ≤ 24: at m = 3 every such learner has mean at least 11/8 > 4/3 [Lean], and for 4 ≤ m ≤ 24 the least such mean exceeds the natural mean [computation], about 3.212894 against 3.103723 at m = 24. The computation is checked against a literal linear programme for m ≤ 7 and reproduced by a second implementation for all m ≤ 24. Nothing is claimed for m > 24.

- **m = 3, by hand and in Lean.** Int₃ has 7 targets, so there are 42 streams, and RL(Int₃) = 11/8, the value page 23 lists. The natural learner's total over the 42 streams is 56, a mean of 4/3. A learner that equalises the two branches (first predictions 3/8, 5/8 and 3/8 at the three points) pays exactly 11/8 on every stream. For the lower bound, take the total over the 42 streams and add once more the loss on six of them: target {1} in the orders (1, 2, 3) and (2, 1, 3), target {1, 2, 3} in the orders (1, 3, 2) and (3, 1, 2), and target {3} in the orders (2, 3, 1) and (3, 2, 1). In this sum every prediction p appears with some weight W₁ on streams whose label is 1 and W₀ on streams whose label is 0, and contributes W₁(1 − p) + W₀p ≥ min(W₀, W₁). These minima add up to 66. Every stream costs at most 11/8, so the total over the 42 streams is at least 66 − 6 · 11/8 = 231/4 = 42 · 11/8.
- **4 ≤ m ≤ 24, by exact computation.** For a state of the version space (the gap lengths before the first positive, the numbers of uncertain points on each side after it) and a remaining budget b, the least expected future loss of a learner whose future loss never exceeds b is a convex piecewise-linear function of b. It is computed exactly, in rational arithmetic, by backward recursion: at each point, the best p subject to the budget on both answers. RL(Int_m) is taken from the game itself, as the least feasible budget, not from R; it equals R(m + 1) for every m ≤ 24.

The means are rounded to six decimal places; the computation compares exact fractions.

| m | RL(Int_m) | natural mean | least mean with worst case ≤ RL(Int_m) | qualifies? |
|---|---|---|---|---|
| 1 | 1/2 | 0.500000 | 0.500000 | yes (equal) |
| 2 | 1 | 1.000000 | 1.000000 | yes (equal) |
| 3 | 11/8 | 1.333333 | 1.375000 | **no** |
| 4 | 27/16 | 1.575758 | 1.647727 | **no** |
| 5 | 63/32 | 1.762500 | 1.822266 | **no** |
| 6 | 139/64 | 1.915152 | 1.983444 | **no** |
| 7 | 303/128 | 2.044007 | 2.109325 | **no** |
| 8 | 647/256 | 2.155985 | 2.233586 | **no** |
| 9 | 1375/512 | 2.255003 | 2.336987 | **no** |
| 10 | 2895/1024 | 2.343991 | 2.430237 | **no** |
| 11 | 6079/2048 | 2.424811 | 2.507688 | **no** |
| 12 | 12575/4096 | 2.498957 | 2.591685 | **no** |
| 13 | 25983/8192 | 2.567459 | 2.665193 | **no** |
| 14 | 53567/16384 | 2.631180 | 2.731706 | **no** |
| 15 | 110335/32768 | 2.690751 | 2.789600 | **no** |
| 16 | 225919/65536 | 2.746718 | 2.852590 | **no** |
| 17 | 462335/131072 | 2.799495 | 2.909947 | **no** |
| 18 | 945407/262144 | 2.849449 | 2.962775 | **no** |
| 19 | 1932287/524288 | 2.896870 | 3.008864 | **no** |
| 20 | 3938815/1048576 | 2.942017 | 3.055165 | **no** |
| 21 | 8026111/2097152 | 2.985100 | 3.096226 | **no** |
| 22 | 16348159/4194304 | 3.026310 | 3.134668 | **no** |
| 23 | 33288191/8388608 | 3.065802 | 3.169801 | **no** |
| 24 | 67430399/16777216 | 3.103723 | 3.212894 | **no** |

At m = 24 the exact values are RL(Int₂₄) = 67430399/16777216 ≈ 4.019165, natural mean 62525381384/20145286161, and least mean with worst case at most RL(Int₂₄) equal to 1625461609246436574123592129/505918222687370351738880000. For 18 ≤ m ≤ 24 the answer does not even depend on the exact value of RL(Int_m): a learner as good on average as the natural one needs a worst case above λ̃(m + 1), the proved upper bound on RL(Int_m) of Proposition 32 (page 25) [computation]. At m = 24 that threshold is about 4.720823, against λ̃(25) = 73/16 = 4.5625.

How it was checked:

- **First implementation**, on the gap and (k_L, k_R) states, in exact fractions. A second pass checks every stored function for exactness segment by segment: its value at the midpoint of each segment equals the chord's, which for a convex function proves linearity on the segment, and it is constant after the last breakpoint. 0 failures over all m ≤ 24. A planted defect, removing some candidate breakpoints, makes the check fire from m = 4 on.
- **Literal linear programme**, one variable per (ordered labelled history, next point), one constraint per stream, for m ≤ 7 (226,051 variables and 146,160 streams at m = 7). Its game value and least mean agree with the recursion. Its dual weights give, by weak duality and in exact fractions, a lower bound on the mean of every learner within the budget, and that bound coincides with the recursion's least mean for 3 ≤ m ≤ 7. So for m ≤ 7 the "no" owes nothing to the recursion.
- **Second implementation**, written without the first: generic version-space states computed by brute force from the explicit class, and every candidate breakpoint of the per-point functions taken. It reproduces every row of the table exactly for m ≤ 24, together with the threshold above. A fully brute-force mode of it agrees up to m = 22.
- **Natural means** recomputed independently for every m ≤ 24, and for m ≤ 11 also from a literal page-21 learner. They equal the natural means of the deterministic result above.

All of these ran on the repository's sandbox workflow on GitHub Actions, December 10, 2026: the first implementation in runs 48651969109 (m ≤ 12), 48650215134 (13 ≤ m ≤ 20) and 48650214747, 48650214924, 48650214881 and 48650214651 (m = 21, 22, 23, 24); the exactness pass in runs 48653502032, 48653501548, 48653501648, 48653502086 and 48653501816 (m ≤ 23) and six runs for m = 24 (48653502135, 48653501518, 48653501773, 48653502000, 48653501836, 48653501966), with the planted defect in run 48653501786; the linear programme in runs 48657153409 (m ≤ 6) and 48657175968 (m = 7); the second implementation in run 48659464879 (its brute-force mode in run 48659470774); the natural means in run 48660816607.

The scripts are in `src/randomised/`, as they were run, and are not part of the gate; the largest runs take a few minutes.

- `rl_recursion.py`, the first implementation, defines `report(m)`; each run appended calls such as `report(24)`.
- `rl_exactness.py` is the exactness pass, appended to `rl_recursion.py` before those calls.
- `referee_lp.py` is the linear programme. It uses NumPy and SciPy for the solve, and the lower bound from its dual weights is then computed in exact fractions. It was run with `MS = [1, …, 6]` and with `MS = [7]`.
- `referee_recursion.py` is the second implementation.
- `referee_natural.py` is the natural-mean check; it shares its code with the second implementation and stops after the natural means.

In these scripts "the author" means the first implementation, not the paper's authors.

Limits of (a):

- In Lean only m = 3 is proved. `not_rlOptimalVariant` ("not for every m") is that m = 3 fact.
- The Lean predictions are rationals. The lower bound argument above holds for real predictions as well, but only in writing.
- `RLOptimal` is defined operationally: every bound that some randomised learner guarantees against every adversary, this learner guarantees too. No value of RL enters the definition. The Lean ties it to the number 11/8 at m = 3 (`rl_value_3`), the value the paper lists for RL(Int₃).
- The "yes" at m = 1, 2 is computation only.
- For m ≥ 8 the first and second implementations rest on the same written reduction, from learners that depend on the whole history to (state, remaining budget). It is exact because the budget constraint is "loss so far plus future loss at most B on every path" and the law of the stream does not depend on the learner, but it is not formalised.
- The comparison is with the deterministic natural learner's mean, as in problem (4), not with the paper's randomised learner of page 26 (predict 0 until the first positive, then optimal randomised threshold learners on the two endpoint chains), whose worst case is at most λ̃(m + 1).

### (b) The Ldim bound held only in expectation: yes at m = 24

A second reading, also posed here: keep problem (4)'s bound Ldim(Int_m), but only in expectation, in Section 9's model. This is a hybrid the paper does not pose: in Section 9 the optimum is RL(Int_m), not Ldim(Int_m), and RL(Int_m) is far below it (about 4.02 against 7 at m = 24), so the worst-case requirement is loose. Under this reading the answer at m = 24 is yes.

The learner is the natural learner, except that at an exact tie it predicts p = 1/2. A tie means a point outside the positives for which exactly half of the remaining candidates for that endpoint put it inside.

- **Its mean equals the natural mean, for every m** [Lean, `rl_mean_eq`]. Given the history, the remaining targets are a product of the left-endpoint and right-endpoint candidates, all equally likely, so at a tie the point is inside with probability exactly 1/2. Predicting 1/2 then costs 1/2 in expectation, the same as the natural learner's 0, and later predictions do not depend on p. In Lean this is an involution on targets: at a left tie the candidates are an interval whose lower half ends at the point x, and reflecting the left endpoint a ↦ 2x + 1 − a keeps the history and flips the label of x (on the right, b ↦ 2x − 1 − b).
- **Its worst-case expected loss at m = 24 is at most 6 ≤ Ldim(Int₂₄) = 7** [Lean, `rl_bound24`, with 6 ≤ Ldim(Int₂₄) proved by an explicit shattered tree; Ldim(Int₂₄) = 7 is the computation above]. Before the first positive the learner predicts 0 and pays only for the first positive. After it, the two sides are independent searches over c_L and c_R endpoint candidates, with c_L + c_R ≤ m + 1. Let Φ(c) be the exact adversarial value of one side, where a wrong majority prediction costs 1 and a tie costs 1/2. Then Φ(1), …, Φ(25) are 0, 1/2, 1, 1, 3/2, 3/2, then 2 for c = 7–10, 5/2 for 11–14, 3 for 15–22 and 7/2 for 23–25, and the worst case is the maximum of 1 + Φ(c_L) + Φ(c_R), which is 6.
- **The same learner qualifies for every m ≤ 30** [computation]: the maximum of 1 + Φ(c_L) + Φ(c_R) over c_L + c_R = m + 1 is at most Ldim(Int_m) for every m ≤ 30 (run 48643217893, `src/randomised/tie_learner_worst_case.py`). Ldim is computed from the recursion of Fact 7 on the gaps before the first positive, with the paper's closed form λ(k_L + 1) + λ(k_R + 1) after it, and its values agree with the deterministic computation above. That this maximum is the learner's worst case is proved in Lean only at m = 24. For other m it rests on the argument above, and for m ≤ 7 the working notes record a check against a brute force over adaptive adversaries on explicit version spaces (run 48629638378), whose script and log are not included.

So this variant is positive at m = 24, where problem (4) for deterministic learners is negative. The two results do not conflict: they admit different learners. The Lean model is the paper's p-model. The equivalent reading with a fresh coin at each step, against an adversary that sees past coins, gives the same expected loss because the learner's later predictions ignore its past coins; that is argued only in writing.

## What is not claimed

- The main result covers learners that never exceed Ldim(Int_m) mistakes: deterministic learners, and randomising learners whose bound holds with probability 1. Learners in Section 9's |p − y| model, whose worst case is bounded only in expectation, are not covered by it. The two randomised variants above treat them, and neither is problem (4) as printed: with the randomised optimum RL(Int_m) as the bound the answer is negative for every 3 ≤ m ≤ 24, and with Ldim(Int_m) held only in expectation it is positive at m = 24. So the negative answer is for deterministic learners (and surely bounded randomising ones), and which reading problem (4)'s "a learner" intends is the authors' call.
- "On average" is taken as the mean over a uniform target from Int_m, including the empty interval, and a uniform order, as on page 21.
- Only m ≤ 30 was computed. Larger m with N(m) > Ldim(Int_m) were not examined, so it is not known how often the problem fails.
- The margin is small (about 0.0067 mistakes at m = 24) but exact.

## Prior work checked (December 2, 2026)

- arXiv lists only v1 of 2611.28727 (November 21, 2026).
- lefttosolve.com has no page for arxiv-2611.28727.
- lefttosolve2/open-math-agents has no statement file, pull request or issue mentioning the id.
- A web search for the problem, and for exact random-order mistake counts of interval learners, found nothing on it.

Checked again December 3, 2026:

- **Follow-ups to the paper.** Four records build on it: three Zenodo preprints and one GitHub repository. None addresses problem (4), the natural learner's average or random-order streams. We have not checked their proofs.
  - Salem Levinstein, *Resolution of Two Conjectures on Exact Littlestone Dimensions of Intervals*, Zenodo, November 25, 2026, [doi:10.5281/zenodo.24536079](https://doi.org/10.5281/zenodo.24536079): states proofs of problem (1) and of Conjecture 31, the first part of problem (3). Its Lean and Python companion is in s66lem/conjectures.
  - Le Duy Phuc, *The Littlestone dimension of axis-parallel boxes on two rows*, Zenodo, November 26, 2026, [doi:10.5281/zenodo.24553871](https://doi.org/10.5281/zenodo.24553871): boxes in a grid with two rows, toward problem (2). It mentions the natural learner only for its worst case.
  - [Jac0xb/littlestone-intervals-lean](https://github.com/Jac0xb/littlestone-intervals-lean) (GitHub, created November 28, 2026): by its README, Lean proofs of the exact randomised Littlestone dimension of Int_m, which it presents as Conjecture 31.
  - Henry Chan Jung, *Randomized Littlestone dimension of discrete intervals and selected segment states*, Zenodo, December 3, 2026, [doi:10.5281/zenodo.24760125](https://doi.org/10.5281/zenodo.24760125): exact checks of values of the paper's cutting game, around Conjecture 31 and problem (3). It states that the randomised dimension of unions of j ≥ 2 intervals remains open.
- **Where we looked.** Zenodo, DataCite, OpenAlex, Crossref, figshare, OSF preprints, arXiv, GitHub code and repository search, and Stack Exchange (MathOverflow, Mathematics, Theoretical Computer Science, Computer Science and Cross Validated). GitHub code search also finds rainwangphy/aftd-platform, whose Lean files cite the paper for some of its definitions and small lemmas, none about averages. We found no record that answers problem (4). Semantic Scholar's keyword search was rate-limited (HTTP 429) and is not counted; its citation list for the paper was empty.

## Credit

Problem (4), the natural learner, Ldim(Int_m) and N(m) are due to Miit Daga and Swarna Priya Ramu. The failure at m = 24 was found by an automated search and checked by hand.

Found by the arXiv sweep (../arxiv-sweeps/) and checked by hand; not refereed.

The randomised variants are posed here. Variant (b), the tie-breaking learner and its Lean proof, is by Claude Opus 5.5 (Anthropic); variant (a), the analysis, the computation and its Lean proof at m = 3, is by Claude Fable 5.2 (Anthropic). Each was refereed by an independent Claude Fable 5.2 agent, which for (a) wrote the literal linear programme, the second implementation and the natural-mean check.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). `LearnerMistakeMean/Main.lean` states problem (4) at one m as `LearnerMean.Problem4At m`, built from the paper's own definitions:

- **The domain.** [m] is `Fin m`, relabelled by x ↦ x − 1. Int_m is the empty labelling together with every interval {a, …, b}.
- **Ldim.** It is defined by the recursion of Fact 7 (`Shatters`, `ldim`).
- **Learners.** A learner is any deterministic function from the history of labelled examples and the next point to a prediction.
- **The worst-case bound.** "At most d mistakes against every adversary" (`MistakeBound`) means at most d mistakes for every target in Int_m and every duplicate-free sequence of points. For a deterministic learner, every play of an adaptive adversary is of this form.
- **The mean.** `mean` averages the mistakes over all targets in Int_m and all permutations of the domain.
- **The natural learner.** `natural` is written from the page-21 text, counting the remaining endpoint candidates. It agrees with the authors' code: their exact natural-learner mean for m ≤ 7 matches the gate, and the Lean totals evaluated by brute force at m = 4 and 5 match it too.

It proves `LearnerMean.not_problem4At_24 : ¬ Problem4At 24` and `LearnerMean.not_problem4 : ¬ Problem4`, where `Problem4 : ∀ m, Problem4At m` is the "for every m" of the problem. The proof has six parts:

- **Adversary forcing.** If the consistent targets shatter to depth r, every learner can be forced into r more mistakes.
- **Orders.** A sum over permutations equals a sum built by choosing the first point and then ordering the rest.
- **Backward induction.** Any potential on histories that satisfies the one-step inequality bounds the total mistakes, over targets and orders, of every learner that keeps the worst-case bound. The same induction gives an upper bound for a fixed learner.
- **Version spaces of intervals.** After any history they are described exactly, and the uncertain points correspond one to one with the moves of the abstract dynamic programme on gap multisets and (kL, kR) states.
- **The dynamic programme.** Its m = 24 tables are certified level by level by `decide +kernel`, and its recursion, budget monotonicity and root values are proved:
  - natural total 579635631078424015011840000 = 62525381384/20145286161 · 301 · 24!;
  - constrained minimum at budget 7 = 580887626057296656924672000 = 2506417370713/805811446440 · 301 · 24!.
  The tables are produced as literal definitions while the file is elaborated, by a small command that evaluates the programme. No proof depends on that evaluation: each table is checked against the recursion by the kernel.
- **Assembly.**
  - ldim(Int₂₄) ≤ 7, because the budget-7 programme is feasible exactly when there is no shattering to depth 8.
  - The natural learner's total is at most the first number.
  - Every learner with at most 7 mistakes has a total of at least the second number.

`LearnerMistakeMean/Audit.lean` fails the build if any theorem it lists depends on `sorryAx` or on an axiom other than the three standard ones. Its output for the two theorems above in the repository's Lean build on main (`lean.yml`, GitHub Actions run 46967257348, December 2, 2026):

```
LearnerMean.not_problem4At_24 depends on: [propext, Classical.choice, Quot.sound]
LearnerMean.not_problem4 depends on: [propext, Classical.choice, Quot.sound]
```

The two randomised variants are in `LearnerMistakeMean/Randomised.lean` and `LearnerMistakeMean/RandomisedRL.lean`, namespace `LearnerMean.Randomised`. They import the definitions above (Int_m, `ldim`, `mean`, `natural` and the sums over orders) rather than copying them.

- **The Section 9 model.** `RLearner m` maps the history and the next point to a rational p, and `loss` adds up |p − y|. `ExpMistakeBound L d` says the loss is at most d for every target in Int_m and every duplicate-free sequence of points, as `MistakeBound` does for mistakes. `rmean` is the mean over targets and permutations, as `mean`.
- **Variant (b).** `RandLdimVariantAt m` says some L with predictions in [0, 1] has `ExpMistakeBound L (ldim (intervals m))` and `rmean L ≤ mean (natural m)`. `rl m` is the natural learner with 1/2 at exact ties. The module proves `rl_mean_eq : ∀ m, rmean (rl m) = mean (natural m)`, `rl_bound24 : ExpMistakeBound (rl 24) 6` (a potential argument whose m = 24 tables are checked by `decide +kernel`), `ldim_ge_6 : 6 ≤ ldim (intervals 24)` and `randLdimVariant_24 : RandLdimVariantAt 24`.
- **Variant (a).** `RLOptimal L` says L's predictions lie in [0, 1] and L guarantees every bound that some such learner guarantees. `RLOptimalVariantAt m` says some RL-optimal L has `rmean L ≤ mean (natural m)`. The module proves `rl_value_3` (some learner has worst case at most 11/8, and none has less), `rlOptimal_iff_3`, `rmean_ge_3` (the lower bound above: the 42 stream losses expanded in the learner's 39 predictions, then `linarith` on the worst-case hypotheses), `natural_mean_3 : mean (natural 3) = 4/3`, `not_rlOptimalVariant_3 : ¬ RLOptimalVariantAt 3` and `not_rlOptimalVariant : ¬ RLOptimalVariant`.

With the variants, `Audit.lean` checks nine theorems. The package was compiled on the repository's Lean sandbox workflow (GitHub Actions run 48662971434, December 10, 2026): `LearnerMistakeMean/Main.lean` built as a module, and `Randomised.lean`, `RandomisedRL.lean` and `Audit.lean` compiled as one file, each in its own section, in import order. Exit 0, and the audit printed:

```
LearnerMean.not_problem4At_24 depends on: [propext, Classical.choice, Quot.sound]
LearnerMean.not_problem4 depends on: [propext, Classical.choice, Quot.sound]
LearnerMean.Randomised.randLdimVariant_24 depends on: [propext, Classical.choice, Quot.sound]
LearnerMean.Randomised.rl_mean_eq depends on: [propext, Classical.choice, Quot.sound]
LearnerMean.Randomised.rl_bound24 depends on: [propext, Classical.choice, Quot.sound]
LearnerMean.Randomised.not_rlOptimalVariant_3 depends on: [propext, Classical.choice, Quot.sound]
LearnerMean.Randomised.not_rlOptimalVariant depends on: [propext, Classical.choice, Quot.sound]
LearnerMean.Randomised.rl_value_3 depends on: [propext, Classical.choice, Quot.sound]
LearnerMean.Randomised.rlOptimal_iff_3 depends on: [propext, Classical.choice, Quot.sound]
```

One planted defect per new module, each rejected on the same workflow:

- **`Randomised.lean`, run 48662970002.** The m = 24 root bound was lowered from 12 to 11, a claimed worst case of 5.5. `decide` reports that the inequality "is false", exit 1, and the audit rejects `randLdimVariant_24` and `rl_bound24` as depending on `sorryAx`.
- **`RandomisedRL.lean`, run 48662970100.** The constant 231/4 in the m = 3 lower bound was raised to 232/4. `linarith` fails, exit 1, and the audit rejects `not_rlOptimalVariant_3`, `not_rlOptimalVariant`, `rl_value_3` and `rlOptimal_iff_3`.

The variants have not yet been through the repository's own Lean build on main (`lean.yml`).

What the Lean does not cover:

- Randomising learners in the main result. The written argument that a randomising learner whose bound holds surely does no better is not formalised. `Problem4At` quantifies over deterministic learners only.
- Variant (a) beyond m = 3, its "yes" at m = 1, 2, and real-valued predictions (the variants' predictions are rationals).
- Variant (b) beyond m = 24, and Ldim(Int₂₄) = 7 (Lean has 6 ≤ Ldim(Int₂₄) ≤ 7).
- m = 25 and 26.
