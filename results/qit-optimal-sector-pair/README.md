# The optimal pair of coupled sectors for two-target unitary complex conjugation (arXiv:2612.18264, Section VIII-B)

**A question from a quantum information paper.** Rashi Adhikari, Marco Túlio Quintino and Michał Studziński, *Optimal quantum circuits for multi-copy unitary complex conjugation*, [arXiv:2612.18264v2](https://arxiv.org/abs/2612.18264v2) (quant-ph; v1 December 11, v2 December 17, 2026), Section VIII-B, page 26: "For two targets, determine whether the wrapped sector is always optimal for d − 1 ≤ k < 2(d − 1) and identify the optimal pair for 1 ≤ k ≤ d − 2." This folder is about the second half, the optimal pair.

**Result: a partial answer.**

- **k = 1 and k = 2.** For every d, the optimal coupled-sector pair is the column (1^{k+2}) together with the balanced two-column sector, (2,1) or (2,2). The paper's two-sector certificate, Eq. (78), is checked in Lean symbolically in d [Lean, run 50567228604]. Optimality then follows from the paper's Theorem 11(2) [source]. That both weights are strictly positive and that this support is the only optimal one comes from exact symbolic computation [computation, run 50568330259].
- **k = 3.** The pattern of all of the paper's finite certificates, column plus balanced, does not persist. Exact computation at every integer d ≤ 200 gives three phases [computation, run 50568330259]:
  - the column + balanced pair for 5 ≤ d ≤ 63;
  - the balanced sector (2,2,1) alone for 64 ≤ d ≤ 66;
  - the pair (3,2) + (2,2,1) for 67 ≤ d ≤ 200.
- **Lean at d = 67 and d = 100.** Every optimum of the paper's simplex programme, Eq. (38), is supported on (3,2) + (2,2,1), with the column at weight 0 [Lean, run 50567228604].
- **Assumed.** The link from Eq. (38) to the circuit fidelity is the paper's Theorem 8, which is used as given and not formalized.
- **Open.** The classification of the optimal pair for k ≥ 3 and all d.

**In plain words.** The paper asks how well k uses of an unknown d-dimensional unitary U can be turned into two parallel uses of its complex conjugate. It reduces the best achievable fidelity to a concave maximisation over probability mixtures of "coupled sectors", the partitions of k + 2 into at most d rows (Theorem 8), and shows that for two targets an optimal mixture needs at most two sectors. The paper's worked cases, and our own exact computations for small d, always pick the same two: the column (1^{k+2}) and the balanced two-column sector. For k = 1 and k = 2 that stays true for every d. For k = 3 it holds up to d = 63. From d = 64 the column drops out. From d = 67 the optimum is a different pair, (3,2) and (2,2,1), at least up to d = 200, as far as computed. So there is no uniform answer of the column + balanced form.

## The question and the setting

Quoted from the rendered pages of arXiv:2612.18264v2. The Section VIII-B text is the same in v1.

- **Section VIII-B, page 26.** "Theorem 8 bounds the number of active sectors without identifying their partitions. For two targets, determine whether the wrapped sector is always optimal for d − 1 ≤ k < 2(d − 1) and identify the optimal pair for 1 ≤ k ≤ d − 2. The single-sector and two-sector tests in Section V-B give explicit inequalities against which such a classification can be checked. For larger target numbers, it is natural to seek parameter ranges where fewer than |Par_d(ℓ)| sectors suffice."
- **The coordinates, Eq. (37), page 8.** For each λ ⊢_d N and β ⊢_d ℓ, with N = k + ℓ: s_{λβ} = Σ_{α⊢_d k} m_α c^λ_{αβ} and q^β_λ = (f^β)² m_β s_{λβ} / (D² m_λ). Here m is the dimension of the U(d) irrep, f^β the dimension of the S_ℓ irrep, c the Littlewood–Richardson coefficient and D = d^ℓ.
- **The programme, Theorem 8(1), Eq. (38), page 8.** "Let Δ(Par_d(N)) = {μ_λ ≥ 0 : Σ_{λ⊢_d N} μ_λ = 1} be the probability simplex over coupled sectors. Then √F_opt(d, k, ℓ) = max_{μ∈Δ(Par_d(N))} Σ_{β⊢_d ℓ} √(Σ_{λ⊢_d N} μ_λ q^β_λ)." Theorem 8(3) adds that an optimum needs "at most two [sectors] for ℓ = 2, […] regardless of d and k."
- **The two-sector certificate, Theorem 11(2), page 13.** For ℓ = 2 the targets are (2) and (1,1). "For 1 ≤ k ≤ d − 2, the column λ₂ = (1^{k+2}) has q^{(2)}_{λ₂} = 0, q^{(1,1)}_{λ₂} = (d − 1)C(d,k)/(2d³C(d,k+2)). Choose a second sector λ₁ and write, locally, a = q^{(2)}_{λ₁} > 0, b = q^{(1,1)}_{λ₂}, and Δ = b − q^{(1,1)}_{λ₁} > 0. If ab ≤ Δ(a + Δ), the best mixture on this segment has μ_{λ₁} = ab/(Δ(a + Δ)), F = b + ab/Δ, t_(2) = ab/Δ, t_(1,1) = b. (78) It is globally optimal whenever the displayed t satisfies Σ_β q^β_λ/t_β ≤ 1 for every coupled sector."
- **The paper's finite cases, Theorem 11(3).** F_opt(4, 2, 2) = 49/304, F_opt(5, 3, 2) = 152/875 and F_opt(6, 4, 2) = 635/3456. "The active pairs in these three cases consist of the balanced two-column sector and the column sector."

**Reading of "optimal pair".** The paper calls the support of an optimal mixture of Eq. (38) the active sectors. The question asks for that support as a function of (d, k). A pair may degenerate to a single sector. The paper does not conjecture that the answer is the column plus the balanced sector; that pair is only what its three finite certificates show.

## What is established

| k | Range of d | Optimal support | Evidence |
|---|---|---|---|
| 1 | every d ≥ 3 | column (1³) + balanced (2,1), both weights positive | Eq. (78) certificate [Lean, `QIT.thmD1`]; optimal by Theorem 11(2) [source]; strictness and uniqueness [computation] |
| 2 | every d ≥ 4 | column (1⁴) + balanced (2,2), both weights positive | Eq. (78) certificate [Lean, `QIT.thmD2`]; optimal by Theorem 11(2) [source]; strictness and uniqueness [computation] |
| 3 | 5 ≤ d ≤ 63 | column (1⁵) + balanced (2,2,1) | [computation] |
| 3 | 64 ≤ d ≤ 66 | balanced (2,2,1) alone | [computation] |
| 3 | 67 ≤ d ≤ 200 | (3,2) + (2,2,1) | [computation]; at d = 67 and 100 [Lean, `QIT.thmC_67`, `QIT.thmC_100`] |
| 4, 5, 6 | up to d = 200 | the same three phases | [computation], below |

**k = 1, 2, closed forms** [computation, run 50568330259; the column and balanced coordinates agree with Lean's closed-form lemmas].

- k = 1: F_opt(d, 1, 2) = 6(d² + d − 3)/(d³(d − 1)(d − 2)(d + 4)), with weight (5d² + 4d − 10)/((d + 4)(d² + d − 3)) on the column.
- k = 2: F_opt(d, 2, 2) = 12(d³ + d² − 11d + 13)/(d²(d − 1)(d − 2)(d − 3)(d² + 7d − 6)), which is 49/304 at d = 4, the paper's value.
- In both cases each weight lies strictly between 0 and 1, and every other partition has strictly positive dual slack, for all d ≥ k + 2. So the column + balanced pair is the only optimal support.

**k = 3 at d = 67** [Lean for the support and the value; computation for the rest].

- The optimum is θ·(2,2,1) + (1 − θ)·(3,2), with θ = 3171816872575/3174760160863. The value is F_opt(67, 3, 2) = 25070227553/24995811939057377.
- The dual of Eq. (39) is t = (508844/1114739862599, 246939/451848586183), with t₁ + t₂ = F. The rows of (3,2) and (2,2,1) equal 1. The largest other row is 2148493757/2151755892, at (3,1,1).
- The best point on the column–balanced segment is the balanced sector alone. Its shortfall from F_opt is strict, but only about 3.4 × 10⁻⁸ of F_opt (float evaluation). The margin is exact but very thin.

**k = 3 at d = 100.** θ = 28693861409689/34489804152778 on (2,2,1), and F_opt(100, 3, 2) = 11562267963/57540550925000000 [Lean]. The relative shortfall of the column–balanced segment is about 1.1 × 10⁻³ (float evaluation).

**k = 4, 5, 6** [computation, run 50568330259, exact at every integer d ≤ 200].

| k | column + balanced up to d = | balanced sector alone | then, up to d = 200 |
|---|---|---|---|
| 4 | 85 | 86–89 | (3,3) + (2,2,2) from d = 90 |
| 5 | 69 | 70–73 | (3,2,2) + (2,2,2,1) from d = 74 |
| 6 | 83 | 84–88 | (3,3,2) + (2,2,2,2) from d = 89 |

An earlier scan with separate code, which tested only the column + balanced certificate at every d ≤ 199, agrees on the last d where that certificate holds for k = 3, …, 6 (63, 85, 69 and 83; run 50556642696).

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe), with modules `QitSectorPair/Defs.lean`, `QitSectorPair/Pair.lean` and `QitSectorPair/Audit.lean`. Defs and Pair are the file compiled in run 50567228604, split in two. Their proofs and definitions are unchanged: only header comments and the namespace lines at the split were added.

**The model.**

- A partition is a list of positive parts. `IsPartH d N l` says that l has at most d parts, is weakly decreasing and sums to N.
- `hookDim d λ` is the hook-content formula for m_λ (the paper's Eq. (166)).
- `s2H` and `s11H` sum m_α over α = λ − e_i − e_j (i ≤ j) such that α is a partition and λ/α is a horizontal strip, respectively a vertical strip. By Pieri these are exactly the α with c^λ_{α,(2)} = 1, respectively c^λ_{α,(1,1)} = 1; all other coefficients are 0.
- `qH2` and `qH11` are Eq. (37) with f^β = 1, m_(2) = d(d + 1)/2, m_(1,1) = d(d − 1)/2 and D = d².
- `FsG d μ` is the square of the right side of Eq. (38), over functions μ that are nonnegative and sum to 1 on `parts5`, the explicit list of the seven partitions of 5.
- `parts5_spec_d` proves that `parts5` is exactly Par_d(5) for every d ≥ 5.
- A second encoding by the Weyl product is cross-checked against the hook-content one for d ≤ 6 (`hook_eq_weyl`).

**The formal statements** (`QitSectorPair/Pair.lean`):

```lean
def ConclC (d : ℕ) (F : ℚ) : Prop :=
  ((∀ l ∈ parts5, 0 ≤ muG d l) ∧ (parts5.map (muG d)).sum = 1 ∧ FsG d (muG d) = (F : ℝ)) ∧
  (∀ μ : List ℕ → ℝ, (∀ l ∈ parts5, 0 ≤ μ l) → (parts5.map μ).sum = 1 → FsG d μ ≤ (F : ℝ)) ∧
  (∀ μ : List ℕ → ℝ, (∀ l ∈ parts5, 0 ≤ μ l) → (parts5.map μ).sum = 1 →
    (∀ l ∈ parts5, l ≠ [1, 1, 1, 1, 1] → l ≠ [2, 2, 1] → μ l = 0) → FsG d μ < (F : ℝ)) ∧
  (∀ μ : List ℕ → ℝ, (∀ l ∈ parts5, 0 ≤ μ l) → (parts5.map μ).sum = 1 →
    ∀ l0 ∈ parts5, l0 ≠ [3, 2] → l0 ≠ [2, 2, 1] → 0 < μ l0 → FsG d μ < (F : ℝ))

theorem thmC_100 : ConclC 100 (11562267963 / 57540550925000000)
theorem thmC_67 : ConclC 67 (25070227553 / 24995811939057377)
theorem not_factsC_66 (t1 t2 F : ℚ) : ¬ FactsC 66 t1 t2 F

theorem thmD1 (d : ℕ) (hd : 3 ≤ d) :
    0 < aP d 3 ∧ 0 < b0P d 3 ∧ 0 < DeltaP d 3 ∧ aP d 3 * b0P d 3 ≤ DeltaP d 3 * (aP d 3 + DeltaP d 3) ∧
    ∀ l : List ℕ, IsPartH d 3 l → qH2 d l / t1P d 3 + qH11 d l / t2P d 3 ≤ 1
theorem thmD2 (d : ℕ) (hd : 4 ≤ d) :
    0 < aP d 4 ∧ 0 < b0P d 4 ∧ 0 < DeltaP d 4 ∧ aP d 4 * b0P d 4 ≤ DeltaP d 4 * (aP d 4 + DeltaP d 4) ∧
    ∀ l : List ℕ, IsPartH d 4 l → qH2 d l / t1P d 4 + qH11 d l / t2P d 4 ≤ 1
```

**What the statements say.**

- `ConclC d F` has four clauses:
  - (i) the mixture μ* = θ·(2,2,1) + (1 − θ)·(3,2) is a probability vector with F(μ*) = F, where θ is computed in the file from the coordinates;
  - (ii) every probability vector gives at most F, so F is the maximum of Eq. (38);
  - (iii) every probability vector supported on the column and the balanced sector gives strictly less than F;
  - (iv) every probability vector with positive weight outside {(3,2), (2,2,1)} gives strictly less than F.
- `thmCG` derives `ConclC` from `FactsC d t₁ t₂ F`, a finite list of rational facts about the dual t of Eq. (39), which the kernel decides at d = 67 and 100 by `decide +kernel`.
  - (ii) is Cauchy–Schwarz against the dual.
  - (iv) uses that every row other than (3,2) and (2,2,1) is strictly below 1.
- `not_factsC_66` shows only that the stationary weight on the (3,2)–(2,2,1) segment exceeds 1 at d = 66, so no certificate of this form exists there. It does not identify the optimum at d = 66.
- `thmD1` and `thmD2` state the hypotheses of the paper's Theorem 11(2) for the column (1^N) and the balanced sector (2^{⌊N/2⌋}, 1^{N mod 2}), N = k + 2:
  - a, b, Δ > 0 and the interior condition ab ≤ Δ(a + Δ);
  - the row bound Σ_β q^β_λ/t_β ≤ 1 for every partition λ of N with at most d parts, with t = (ab/Δ, b) as in Eq. (78).
- How `thmD1` and `thmD2` are proved: the kernel evaluates the d-independent data, namely which α occur and the content and hook of each box. `field_simp` and `ring` then give closed forms in d, for example q^{(1,1)} of (1⁴) = 6(d − 1)/(d³(d − 2)(d − 3)), which is the paper's Eq. (77) at k = 2.
- That the pair is then optimal is Theorem 11(2) (weak duality and attainment on the segment). It is not formalized here.

**Audit.** `QitSectorPair/Audit.lean` fails the build on `sorryAx` or on any axiom other than the standard three. It covers fourteen theorems:

- the main results `thmC_67`, `thmC_100`, `thmCG`, `not_factsC_66`, `thmD1` and `thmD2`;
- the data `factsC_67`, `factsC_100` and `thetaC_sanity`;
- the encoding `parts5_spec`, `parts5_spec_d`, `hook_eq_weyl`, `weylDim_sanity` and `q_sanity_642`.

No proof uses `sorry`, `native_decide`, `bv_decide` or `implemented_by`. Finite checks use `decide +kernel`.

**Compiles** (repository Lean sandbox, December 19, 2026).

- The original single file compiled with exit 0 (run 50567228604). It printed `[propext, Classical.choice, Quot.sound]` for `weylDim_sanity`, `q_sanity_642`, `hook_eq_weyl`, `parts5_spec`, `factsC_100`, `factsC_67`, `thetaC_sanity`, `thmC_100`, `thmC_67`, `not_factsC_66`, `thmD1` and `thmD2`.
- The package's three modules were concatenated into one file and compiled with the audit (run 50569731337, exit 0). The audit printed `[propext, Classical.choice, Quot.sound]` for all fourteen audited theorems, and the twelve `#print axioms` lines of the original file printed the same.

**Planted defects.** Altered copies were compiled in the same sandbox, and each failed, as it should. A failing proof shows only that the proof depends on the change. That each altered statement is false comes from the reason given.

- **F at d = 67 raised in the last digit, in the package file** (run 50569768397, exit 1). In `thmC_67`, F was changed from 25070227553/24995811939057377 to 25070227554/24995811939057377. Lean rejects the proof with a type mismatch: `factsC_67` certifies the true F, not the altered one. The audit then stops the build with "QIT.thmC_67 depends on sorryAx, which is not one of propext, Classical.choice, Quot.sound". These are the only two errors. The altered statement is false: clause (i) pins F(μ*) to the true value.
- **F at d = 67 lowered by a relative 10⁻¹² in `FactsC`** (run 50565884316, exit 1). The kernel rejects it, while `thmC_67` passes in the same file.
- **The same at d = 100, together with the row bound of `thmD2` lowered to 99/100** (run 50566884439, exit 1). Both fail, in `defectC100` and inside `thmD2`.
- **The row bound of `thmD1` lowered to 99/100** (run 50565905115, exit 1). It fails inside `thmD1`, while `thmD2` passes in the same file. The balanced row equals 1, so the altered statement is false.

The last three defects are earlier runs on the single file, before clause (iv) and the d = 66 boundary were added. Their Theorem C defects are added theorems (`defectC67`, `defectC100`) that state the false data through the same `FactsC` checker; they are not changed statements in the package file. Each of those files also carries a passing control, which shows that the checker evaluates to false on the planted data rather than getting stuck. Only run 50569768397 is a defect in the package file itself.

The package's Lake build passed in `lean.yml` run 50573135883 (December 19, 2026), in the step that builds memory-heavy kernel computations one package at a time (its first build in the shared parallel step was killed, run 50570520151), its audit printing only the three standard axioms.

## Computations

These exact computations ran on the repository's sandbox workflows. Their scripts are not in the repository. They support the [computation] claims above and are not part of the Lean proof.

- **Independent review run 50568330259.** The reviewer wrote this code from Eq. (37), Pieri's rule, the hook-content formula, Theorem 8 and Proposition 9, using exact rationals and sympy, without reading the authoring code. It accepts a support of size 1 or 2 only with an exact dual certificate. Since (38) is concave, KKT conditions are necessary and sufficient, and Theorem 8(3) caps the support at two, a certified support is the optimum. The run gives:
  - the paper's three values in Theorem 11(3) as positive controls;
  - the k = 1, 2 closed forms and their strict positivity, symbolically in d;
  - the sweep for k = 1, …, 6 at every d ≤ 200;
  - the d = 67 and d = 100 certificates, identical to the Lean data.
- **Independent review run 50569020008.** At d = 67 and 100 it recomputes the dual t, every row sum, and the stationary weight on the column–balanced segment. These agree with `factsC_67`, `factsC_100` and `thetaC_sanity`.
- **Authoring track.**
  - Run 50556642696 tested the column + balanced certificate at every d ≤ 199 for N = 5, …, 10.
  - Runs 50552081438 and 50552085123 found the column + balanced certificate exact for every 3 ≤ d ≤ 25 and 1 ≤ k ≤ d − 2. Run 50554604319 found it the unique optimum for d ≤ 18.
  - Runs 50562358685 and 50557725945 checked the d = 67 and d = 100 certificates.
  - Runs 50558468121 and 50558162649 rechecked them from Pieri and hook-content alone.
  - Run 50567178000 checked the dimension identity Σ_λ m_λ s_{λβ} = m_β Σ_α m_α² at seven (d, k) pairs, as a consistency check of the strip enumeration.

## What is not claimed

- **Not a solution of the question.** For k ≥ 3 the optimal pair is classified only up to d = 200, by computation (k ≤ 6). Lean covers k = 3 only at d = 67 and d = 100. Which pair is optimal beyond d = 200 is not established.
- **Not a disproof of a conjecture.** The authors made none. The column + balanced pair is only the pattern in their finite certificates, and it already stops being optimal at d = 64 for k = 3, where the column drops out; d = 67 is the first d at which the optimum leaves the column–balanced segment.
- **Not everything in Lean.**
  - Theorem 8, the link from Eq. (38) to the circuit fidelity, is used as given. So "optimal" means optimal for Eq. (38) as written.
  - For k = 1, 2, Lean proves the Eq. (78) certificate. Optimality is the paper's Theorem 11(2), and strictness and uniqueness are computation.
  - Uniqueness of the weight θ on the pair at d = 67 and 100 is not formalized; it would follow from strict concavity.
  - The optimum on 64 ≤ d ≤ 66 is computation only.
  - The hook-content and Weyl encodings are checked against each other only for d ≤ 6. Theorems C and D use the hook-content encoding throughout, and the independent review reproduces their values.
- **Single-source claims, not rechecked.** The authoring track's proof agent reported, from sympy root isolation, that the column + balanced certificate fails for every d above the threshold, and gave thresholds for N = 9, …, 12. A second agent did not recheck either.
- **Not a minimality claim.** (d, k) = (67, 3) has the smallest d at which the optimal support is not contained in {column, balanced} among the cases checked: k ≤ 10 at every d (partly from the single-source thresholds) and d ≤ 25 at every k. A further run found the column + balanced certificate exact for 11 ≤ k ≤ 43 and d ≤ 66 (run 50562384944). The case k ≥ 44 with d ≤ 66 was not checked.
- **Not fully checked.** One independent reviewer (Claude Opus 5.5) did the following:
  - checked the Lean definitions and statements against the paper;
  - tied the run artefact of 50567228604 to the compiled file;
  - recomputed every load-bearing number with separate code;
  - searched for prior work.

  The reviewer did not rerun the earlier planted defects. No human has checked the result.
- **Not refereed.**

## Prior work checked (December 19, 2026)

We found no record of an answer to the pair question. No search proves novelty, the paper is about a week old, and the authors may know more than they wrote.

- **The first half of Section VIII-B**, the wrapped sector for d − 1 ≤ k < 2(d − 1), was answered by an anonymous note on Zenodo, [doi:10.5281/zenodo.25430302](https://doi.org/10.5281/zenodo.25430302) (December 19, 2026). By its own account, it proves that the wrapped sector is the unique maximiser of Eq. (38) for every d ≥ 2; we have not checked that proof. Its Remark 2 says: "The second question in Section VIII-B of [1] (1 ≤ k ≤ d − 2) is not addressed here." This folder makes no claim on the first half.
- **Citations and records.** DataCite lists only the paper's DOI and the Zenodo note's two DOIs on this topic. INSPIRE lists no citations. The arXiv API finds no follow-up in quant-ph. Semantic Scholar could not be checked (rate-limited).
- **GitHub.** A code search for the identifier found only arXiv feed mirrors, digests and wikis. An issue and pull-request search found nothing. Scoped searches in the-omega-institute/trureturing, lefttosolve2/open-math-agents and Naixu-Guo/quantum-open-problems found nothing on this question.

## Credit

The question, the programme (Theorem 8), the coordinates and the two-sector certificate (Theorem 11) are due to Rashi Adhikari, Marco Túlio Quintino and Michał Studziński. The first half of Section VIII-B was answered in the anonymous Zenodo note doi:10.5281/zenodo.25430302, which states that it does not address the pair question.

Claude Opus 5.5 (Anthropic) agents did the computations, found the values of d at which the column + balanced pattern stops (for k = 3, d = 64 and d = 67) and wrote the Lean proofs. An independent Claude Opus 5.5 (Anthropic) agent reviewed the statements against the paper, recomputed the results with separate code and searched for prior work. The folder was assembled with Claude Opus 5.5 (Anthropic). No human has checked the result. Not refereed.
