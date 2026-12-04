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

## What is not claimed

- The result covers learners that never exceed Ldim(Int_m) mistakes: deterministic learners, and randomising learners whose bound holds with probability 1. Section 9 of the paper also considers randomised learners that "pay |p − y| in expectation". A learner whose worst case is bounded only in expectation is not covered, and under that reading the answer at m = 24 appears to be positive: an independent review (December 3, 2026) derived by hand that the natural learner predicting p = 1/2 at exact ties keeps the natural learner's mean and has worst-case expected loss 6 ≤ 7. That derivation has not been machine-checked. So the negative answer is for deterministic learners only, and problem (4) as worded ("a learner") is not settled for randomised learners in expectation.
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

`LearnerMistakeMean/Audit.lean` fails the build if either theorem depends on `sorryAx` or on an axiom other than the three standard ones. Its output in the repository's Lean build on main (`lean.yml`, GitHub Actions run 46967257348, December 2, 2026):

```
LearnerMean.not_problem4At_24 depends on: [propext, Classical.choice, Quot.sound]
LearnerMean.not_problem4 depends on: [propext, Classical.choice, Quot.sound]
```

What the Lean does not cover:

- Randomising learners. The written argument that a randomising learner whose bound holds surely does no better is not formalised. The Lean statement quantifies over deterministic learners only.
- The expected-loss reading of Section 9.
- m = 25 and 26.
