# Fang–Xu–Zhu Conjecture 2 on deep holes of twisted Reed–Solomon codes is false at k = 2

**A conjecture from a coding theory paper.** Weijun Fang, Jingke Xu and Ruiqi Zhu, *Deep Holes of Twisted Reed-Solomon Codes*, [arXiv:2403.11436v2](https://arxiv.org/abs/2403.11436v2) (cs.IT, May 30, 2025; journal version in Finite Fields and Their Applications 108 (2025), 102680), Section 5, page 29: "Conjecture 2. For 2 ≤ k ≤ q − 4, all deep holes of TRS_k(F_q, θ) have generating polynomials f(x) = ax^k + f_{k,θ}(x) with a ≠ 0 and f_{k,θ}(x) ∈ S_{k,θ}." Qi Liu, Xuefei Wu and Haiyan Zhou, [arXiv:2612.28788v1](https://arxiv.org/abs/2612.28788v1) (December 17, 2026), Remark 5.3, restate it as open and give a partial answer.

**Result.** The conjecture is false at k = 2 for every finite field with q ≥ 7 elements and every θ ≠ 0, which is its whole k = 2 range [Lean, run 50565140049; package text, run 50567722023]. At k = 2 every codeword f₀ + f₁(x + θx²) takes the same value at the two points 0 and −θ⁻¹. So swapping the values of the standard deep hole x² at these two points gives another deep hole, and that word is not standard [Lean]; its generating polynomial has degree q − 2 [written]. An explicit instance at q = 7, θ = 1 is also checked in Lean [Lean, run 50562262939].

**Structural, and only at k = 2.** The twisted code has repeated coordinates only when k = 2; for k ≥ 3 the generator columns (1, α, …, α^{k−2}, α^{k−1} + θα^k) are pairwise distinct, and this mechanism does not exist [written]. But raising the lower limit to k = 3 does not rescue the statement as written: an exhaustive computation, without Lean, also finds a non-standard deep hole at q = 8, k = 3 [computation, runs 50553785875, 50556861245 and 50557479489]. Whether the conjecture holds for 3 ≤ k ≤ q − 4 when q is large remains open; this folder does not touch it.

**In plain words.** A Reed–Solomon-type code is the set of value tables of low-degree polynomials on a finite field. A deep hole is a table that is as far as possible from every codeword. The paper twists the top monomial, x^{k−1} becomes x^{k−1} + θx^k, and conjectures that the deep holes of the twisted code are exactly the obvious ones. When k = 2 the code consists of the tables of f₀ + f₁(x + θx²), and x + θx² vanishes at both 0 and −θ⁻¹, so no codeword can tell these two positions apart. Exchanging the two entries of a deep hole therefore keeps it exactly as far from the code, but the exchanged table is no longer one of the obvious ones.

## The statement

Read from the rendered PDF of arXiv:2403.11436v2. The reviewer compared the v1 text (March 18, 2024) on the definitions and Conjecture 2 and found it the same.

- Section 1.1, page 3: "Suppose 2 ≤ k < n and A = {α_1, α_2, ⋯, α_n} ⊆ F_q. Let θ ≠ 0 ∈ F_q (when θ = 0, the TRS code defined below is just the RS code) and S_{k,θ} ≜ {f_{k,θ}(x) ≜ Σ_{i=0}^{k−2} f_i x^i + f_{k−1}(x^{k−1} + θx^k) : f_0, f_1, ⋯, f_{k−1} ∈ F_q}. (1)"
- Definition 3, page 3: "The TRS code TRS_k(A, θ) is defined as TRS_k(A, θ) ≜ {(f(α_1), f(α_2), ⋯, f(α_n)) : f ∈ S_{k,θ}}."
- Introduction, page 2: "For any vector u ∈ F_q^n, we define its error distance to the code C as d(u, C) = min_{c∈C} d(u, c). Then the covering radius ρ(C) of C is defined as the maximum error distance, i.e., ρ(C) = max_{u∈F_q^n} d(u, C). The vectors achieving maximum error distance are called deep holes of the code."
- Definition 2, page 2: "The generating polynomial of a vector u ∈ F_q^n is defined as the unique polynomial f(x) ∈ F_q[x] with deg(f) ≤ n − 1 and f(α_i) = u_i for i = 1, 2, ⋯, n."
- Section 5, page 28: "Investigating the case of k is relatively small might be an interesting problem for future work. Furthermore, based on our results and Conjecture 1 for RS codes, we propose the following conjecture on the completeness of deep holes for TRS codes."
- Section 5, page 29: "Conjecture 2. For 2 ≤ k ≤ q − 4, all deep holes of TRS_k(F_q, θ) have generating polynomials f(x) = ax^k + f_{k,θ}(x) with a ≠ 0 and f_{k,θ}(x) ∈ S_{k,θ}."
- arXiv:2612.28788v1, Remark 5.3, page 16: "Following [7, Theorem 5], a standard deep hole is one whose generating polynomial has the form ax^k + f_{k,θ}(x) with a ∈ F_q^* and f_{k,θ} ∈ S_{k,θ}. In [7, Conjecture 2], it is conjectured that for 2 ≤ k ≤ q − 4, all deep holes of TRS_k(F_q, θ) are standard. The above theorem gives a partial answer to this conjecture." Its Theorem 5.2 assumes q ≥ 13, char(F_q) ≥ 5 and 3 ≤ k ≤ q − 5.

**Definitions used here.** Full length means A = F_q, so n = q and a word is a function F_q → F_q. TRS_k(F_q, θ) is the set of evaluation tables of the polynomials in S_{k,θ}. A word u is a deep hole if d(u, C) is the maximum of d(v, C) over all words v. A word is *standard* if it is the evaluation table of ax^k + f_{k,θ} with a ≠ 0 and f_{k,θ} ∈ S_{k,θ}. Since ax^k + f_{k,θ} has degree at most k ≤ q − 1, this is the same as having that generating polynomial.

**The statement proved.** For every finite field F_q with q ≥ 7 and every θ ∈ F_q^*, TRS_2(F_q, θ) has a deep hole that is not standard. Since k = 2 satisfies 2 ≤ k ≤ q − 4 exactly when q ≥ 6, and no field has 6 elements, this is the whole k = 2 range of Conjecture 2 [Lean].

## The argument

Put k = 2, h(x) = x + θx² and β = −θ⁻¹ ≠ 0, so TRS_2(F_q, θ) = {f₀ + f₁h}.

1. **Two coordinates the code cannot separate.** h(0) = 0 and h(β) = β(1 + θβ) = 0. So every codeword takes the value f₀ at both 0 and β, and the transposition τ of 0 and β fixes every codeword. Hence d(u ∘ τ, c) = d(u, c) for every word u and codeword c, and d(u ∘ τ, C) = d(u, C) [Lean, `hamming_comp`, `errDist_comp`].
2. **The covering radius is q − 2** [Lean, `errDist_le`, `errDist_sq`]. Every word v is within q − 2 of the code: pick b ∉ {0, β} (possible as q ≥ 3), so h(b) ≠ 0, and fit f₀, f₁ to v at 0 and b. And x² is at distance at least q − 2 from every codeword: x² − f₀ − f₁h = (1 − θf₁)x² − f₁x − f₀ is a nonzero polynomial of degree at most 2, so it has at most 2 roots. This reproves, at k = 2, the paper's Theorem 4 (ρ = n − k) and the fact that x² is a deep hole, without using either.
3. **The witness is a deep hole.** w = x² ∘ τ has d(w, C) = d(x², C) = q − 2 by steps 1 and 2 [Lean, `w_deepHole`]. Explicitly, w(0) = θ⁻², w(β) = 0, and w(α) = α² elsewhere.
4. **The witness is not standard** [Lean, `w_not_standard`]. Suppose w = ax² + f₀ + f₁h. Then (a + θf₁ − 1)x² + f₁x + f₀ vanishes at the q − 2 ≥ 3 points outside {0, β}, so it is the zero polynomial and f₀ = 0. Evaluating at 0 gives θ⁻² = 0, a contradiction. This shows that w is not the table of any polynomial of degree at most 2; its generating polynomial is x² + θ⁻²((x + θ⁻¹)^{q−1} − x^{q−1}), of degree exactly q − 2 [written].

Characteristic 2 needs no change: there β = θ⁻¹. The paper's proved ranges, (3q − 4)/4 ≤ k ≤ q − 4 for even q ≥ 8 and (3q + 3√q − 7)/4 ≤ k ≤ q − 4 for odd q > 16, and Theorem 5.2 of arXiv:2612.28788 (3 ≤ k ≤ q − 5) do not reach k = 2, so nothing proved is contradicted [written].

**Why only k = 2** [written]. For k ≥ 3 the generator column at α is (1, α, …, α^{k−2}, α^{k−1} + θα^k), and its second entry α already separates all points, so TRS_k(F_q, θ) has no repeated coordinates. At k = 2 there are many more such pairs: h(α) = h(−θ⁻¹ − α) for every α, which pairs every point except −(2θ)⁻¹ in odd characteristic and pairs α with α + θ⁻¹ in characteristic 2. Each pair gives more non-standard deep holes by the same swap.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). Its modules split two files that were compiled on their own; the proofs are unchanged, and the split only removes the definitions block that both files repeated.

- `TwistedRS/Defs.lean`: the definitions and `Conjecture2`.
- `TwistedRS/General.lean`: the k = 2 theorem for every finite field (from the file compiled in run 50565140049, recompiled byte for byte by the reviewer in run 50566398015).
- `TwistedRS/Q7.lean`: the explicit word at q = 7 (from the file compiled in run 50562262939).
- `TwistedRS/Main.lean`: imports both and lists the headline theorems.
- `TwistedRS/Audit.lean`: fails the build on `sorryAx` or any axiom other than the standard three, for the seven theorems in the table below.

**The formal statement** (`TwistedRS/Defs.lean` and `TwistedRS/General.lean`):

```lean
noncomputable def S (k : ℕ) (θ : F) (f : ℕ → F) : F[X] :=
  (∑ i ∈ Finset.range (k - 1), C (f i) * X ^ i) + C (f (k - 1)) * (X ^ (k - 1) + C θ * X ^ k)
def code (k : ℕ) (θ : F) : Set (F → F) := {c | ∃ f : ℕ → F, c = fun α => (S k θ f).eval α}
noncomputable def errDist (k : ℕ) (θ : F) (u : F → F) : ℕ :=
  sInf ((fun c => hammingDist u c) '' code k θ)
def IsDeepHole (k : ℕ) (θ : F) (u : F → F) : Prop := ∀ v : F → F, errDist k θ v ≤ errDist k θ u
def IsStandard (k : ℕ) (θ : F) (u : F → F) : Prop :=
  ∃ a : F, a ≠ 0 ∧ ∃ f : ℕ → F, ∀ α : F, u α = (C a * X ^ k + S k θ f).eval α

def Conjecture2 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) (θ : F),
    θ ≠ 0 → 2 ≤ k → k + 4 ≤ Fintype.card F → ∀ u : F → F, IsDeepHole k θ u → IsStandard k θ u

theorem conjecture2_false_k2 (θ : F) (hθ : θ ≠ 0) (hq : 6 ≤ Fintype.card F) :
    ∃ u : F → F, IsDeepHole 2 θ u ∧ ¬ IsStandard 2 θ u
```

Here `F` is any finite field (`Field F`, `Fintype F`, `DecidableEq F`). `IsDeepHole` is the paper's definition verbatim and assumes no value of the covering radius. `IsStandard` asks only that u be the evaluation table of some ax^k + f_{k,θ}; this is the weaker of the two readings of "has generating polynomial", so its negation is the stronger statement. The hypothesis `6 ≤ Fintype.card F` is the conjecture's k = 2 range and means q ≥ 7.

**The theorems.**

| Theorem | What it proves |
|---|---|
| `TRSConj2.General.w_deepHole` | for q ≥ 3 and θ ≠ 0, x² with its values at 0 and −θ⁻¹ swapped is a deep hole of TRS_2(F_q, θ) |
| `TRSConj2.General.w_not_standard` | for q ≥ 5 and θ ≠ 0, that word is not standard |
| `TRSConj2.General.conjecture2_false_k2` | the statement above, for q ≥ 7 (hypothesis q ≥ 6) |
| `conjecture2_false'` | `¬ Conjecture2`, from the theorem above at F_7, θ = 1 |
| `TRSConj2.Q7.u_deepHole`, `TRSConj2.Q7.u_not_standard` | at q = 7, k = 2, θ = 1, the word (u(0), …, u(6)) = (0, 0, 6, 3, 1, 3, 1) is a deep hole and not standard; the kernel checks the 49 codeword distances and all 343 polynomials of degree at most 2 by evaluation |
| `conjecture2_false` | `¬ Conjecture2`, from the q = 7 word |

The q = 7 word is the standard deep hole 4x² + 3x = x² + 3(x + x²), whose table is (0, 0, 1, 3, 6, 3, 1), with its values at 2 and 4 swapped; x + x² takes the same value 6 at both. No proof uses `native_decide`.

**Compiler output.** The general file compiled in the repository's Lean sandbox on December 19, 2026 (run 50565140049, exit 0), and a byte copy compiled again in the reviewer's run 50566398015 (exit 0):

```
'TRSConj2.General.conjecture2_false_k2' depends on axioms: [propext, Classical.choice, Quot.sound]
'conjecture2_false'' depends on axioms: [propext, Classical.choice, Quot.sound]
[exit 0]
```

The q = 7 file compiled in run 50562262939 (exit 0); `conjecture2_false`, `TRSConj2.Q7.u_deepHole` and `TRSConj2.Q7.u_not_standard` each depend on `[propext, Classical.choice, Quot.sound]`.

The package's five modules, `Defs`, `General`, `Q7`, `Main` and `Audit`, also compiled as one file in the same sandbox, each module wrapped in its own `section` so that no `open` or `variable` leaks from one module into the next (run 50567722023, December 19, 2026, exit 0). Besides the five `#print axioms` lines of `General` and `Q7`, which repeat the output above, the audit printed:

```
TRSConj2.General.conjecture2_false_k2 depends on: [propext, Classical.choice, Quot.sound]
TRSConj2.General.w_deepHole depends on: [propext, Classical.choice, Quot.sound]
TRSConj2.General.w_not_standard depends on: [propext, Classical.choice, Quot.sound]
conjecture2_false' depends on: [propext, Classical.choice, Quot.sound]
conjecture2_false depends on: [propext, Classical.choice, Quot.sound]
TRSConj2.Q7.u_deepHole depends on: [propext, Classical.choice, Quot.sound]
TRSConj2.Q7.u_not_standard depends on: [propext, Classical.choice, Quot.sound]
[exit 0]
```

The package's own Lake build, with the repository's other Lean, passed in `lean.yml` run 50573135883 (December 19, 2026), its audit printing only the three standard axioms.

**Planted defects.** Altered copies were compiled in the same sandbox, and every one failed, as it should. A failing proof shows only that the proof depends on the change. That each altered statement is false comes from the reason given.

- **The package without the swap** (run 50568063128, exit 1): in the five-module file of run 50567722023, the witness `w` was changed from x² ∘ τ to x² itself. Lean rejects `w_deepHole` (the rewrite by `errDist_comp` finds no swap to remove) and `w_not_standard` (the step w(0) = θ⁻² is left unsolved), and the audit stops the build with "TRSConj2.General.conjecture2_false_k2 depends on sorryAx, which is not one of propext, Classical.choice, Quot.sound", and the same for `w_deepHole`, `w_not_standard` and `conjecture2_false'`. The q = 7 theorems, which do not use `w`, still pass the audit. The altered `w_not_standard` is false: x² is standard (a = 1, f = 0).

- **The general file without the swap** (run 50565154122, exit 1): the witness was replaced by x² itself. The non-standardness proof is left with the false goal `0 = θ ^ 2`, and the deep-hole step fails because the swap is gone. The altered statement is false: x² is standard (a = 1, f = 0).
- **A larger radius, in the general file** (run 50565168290, exit 1): the distance bound was raised to q − 1. It fails where the proof's `show` and the use site no longer match the statement, not in the arithmetic, so it is the weaker control. The altered statement is false: every word is within q − 2 of the code (step 2).
- **The q = 7 witness replaced by x²** (run 50562280029, exit 1): the kernel evaluates `not_quadratic` to false. The altered statement is false: x² is standard.
- **Distance 6 claimed at q = 7** (run 50562292083, exit 1): the kernel evaluates `far` to false. The altered statement is false: the covering radius is 5.

## Computations

These exact computations ran on the repository's sandbox workflows. They are supporting evidence, not part of the Lean proof, and their scripts are not in the repository. All use θ = 1; the rescaling x ↦ λx carries TRS_k(F_q, θ) onto TRS_k(F_q, λθ) and preserves standardness, so the counts are the same for every θ ≠ 0 [written; run 50553785875 also checks a second θ for q ≤ 9].

- **Two searches.** A coset search over all q^{q−k} syndromes (run 50553785875) and a backtracking search over words vanishing on an information set (run 50556861245) agree on every case both cover. In every case the covering radius is q − k, as the paper's Theorem 4 says, and every standard coset is deep.
- **k = 2.** Complete counts of deep-hole cosets (standard + non-standard): q = 7: 6 + 18; q = 8: 7 + 273; q = 9: 8 + 56; q = 11: 10 + 150; q = 13: 12 + 372; q = 16: 15 + 71,025; q = 17: 16 + 2,032. Incomplete searches also found non-standard deep holes at q = 19, 23 and 25; at q = 27 and 32 none was found within 60 s, which settles nothing. For odd q the non-standard counts equal (q − 1)/2 · (2^{(q−1)/2} − 2), the number of cosets that the swaps inside the pairs described under "Why only k = 2" produce from the standard cosets [written lower bound; equality by computation]. For even q they exceed the swap count, so even q has other non-standard deep holes, which this folder does not explain.
- **k = 3.** Over F_8 = F_2[w]/(w³ + w + 1), there are 14 deep-hole cosets: the 7 standard ones and the 7 cosets of a(x⁴ + x⁵), a ≠ 0, which are not standard. For q = 7, 9, 11, 13, 16 and 17 every deep hole at k = 3 is standard.
- **k ≥ 4.** (8, 4), (9, 4), (9, 5), (11, 4), (11, 5), (11, 6), (11, 7), (13, 7), (13, 8) and (13, 9): only standard deep holes.
- **Independent check** (run 50557479489), written from the definitions by a different agent without seeing the search code. It enumerated all 7^7 words at q = 7 and all cosets at q = 8, k = 3, and computed the covering radius rather than assuming it. It confirmed the q = 7 word, the (7, 2) counts 24 and 6, the (8, 3) witness and its coset structure, and that (7, 3) has only standard deep holes.

## What is not claimed

- **No claim about intent.** The paper allows k = 2 in its setup ("Suppose 2 ≤ k < n") and proves its Theorems 4 and 5 there. The k = 2 lower limit matches Conjecture 1 for Reed–Solomon codes, where k = 2 causes no repeated coordinates. We say only that the stated range includes k = 2, where the conjecture fails for a structural reason.
- **Not a corrected conjecture.** The q = 8, k = 3 case shows that 3 ≤ k ≤ q − 4 is not true as written either. That case is computation only, with no Lean, and the reviewer did not re-derive it. Whether the conjecture holds for 3 ≤ k ≤ q − 4 when q is large is open and untouched here.
- **Not depth.** The mechanism is elementary: TRS_2(F_q, θ) is a non-MDS code with two identical coordinates. Experts may find the k = 2 failure obvious once it is noticed.
- **Not fully checked.** Separate Claude Opus 5.5 agents made an adversarial hand check of the general proof, an independent code check of the computations, a statement review of the definitions and the q = 7 file, and a final statement review and novelty pass that recompiled the general file (run 50566398015). No human has checked the result.
- **Not refereed.**

## Prior work checked (December 19, 2026)

None found in the sources searched. No search proves novelty.

- **Covered.** The full texts of arXiv:2403.11436 v1 and v2, arXiv:2612.28788 (which calls the conjecture open in Remark 5.3 and does not mention k = 2), arXiv:2509.08526 (Gu, Wang and Zhang, a different family of twisted codes) and arXiv:2605.12133 (which only cites the paper). OpenAlex lists 10 works citing the journal version and 9 citing the ISIT 2024 version; these were screened by title, and only the two arXiv papers above were opened. GitHub code and issue searches for both arXiv identifiers and for "twisted Reed-Solomon deep hole"; the notes of one public project that worked on this conjecture in July and August 2026 treat it as open, report only standard deep holes at q = 9, k = 3, and do not mention k = 2. Searches of two public result trackers, a DataCite query, the arXiv API and two web searches found no counterexample.
- **Not covered.** The journal full text of Fang–Xu–Zhu (Finite Fields and Their Applications 108 (2025), 102680), the full text of Cheng–Wu–Zhou (Finite Fields and Their Applications 117 (2027), 102882), the full text of the ISIT 2024 version, Semantic Scholar, Google Scholar, MathSciNet and zbMATH, the remaining OpenAlex citers beyond their titles, and two GitHub code-search hits that were not opened (by context, literature lists on proximity gaps). The k = 2 failure may also sit unstated in a referee report or a later version.

## Credit

The conjecture, the definitions and Theorems 4 and 5 are due to Weijun Fang, Jingke Xu and Ruiqi Zhu. The restatement as open is due to Qi Liu, Xuefei Wu and Haiyan Zhou. Claude Opus 5.5 (Anthropic) agents found the argument, ran the searches and wrote the Lean proofs; no GPT-6.2 Astra run was involved. Separate Claude Opus 5.5 (Anthropic) agents reviewed the statement, checked the proof and the computations, and searched for prior work. The folder was assembled with Claude Opus 5.5 (Anthropic). No human has checked the result. Not refereed.
