# The sporadic and Gold [243, 12, 144] ternary codes of arXiv:2612.21407 are not equivalent

**A question from a coding theory paper.** Haibo Liu, Keli Pu and Qunying Liao, *Trace-Punctured Ternary Codes from Planar Functions*, [arXiv:2612.21407v1](https://arxiv.org/abs/2612.21407v1) (cs.IT, December 14, 2026), Section IV-E, page 21: "The equivalence of the sporadic and Gold [243, 12, 144] codes remains open."

**Result.** The one-layer code C_{F1,1} of Example 20 (K = F_3[X]/(X^6 + X + 2), ρ = α^91, t = 1) is not monomially equivalent, hence not permutation equivalent, to the Gold code C_{x^10,1} [Lean, run 50548885448; span step written plus computation, run 50552353549]. No permutation of the 243 coordinates, combined with nonzero scalars on the coordinates, maps one code onto the other. The invariant is the dimension of the Schur square, the span of all coordinatewise products of two codewords: it is at most 68 for the Gold code and at least 71 for the sporadic code [Lean], and a monomial map preserves it [Lean]. The exact values, 68 and 71, come from computation (runs 50544928440 and 50552353549; scripts not in the repository).

**Which Gold code.** The paper does not fix t for the Gold code (Corollary 15 holds "for every t"). All Gold codes C_{x^10,t} are permutation equivalent to C_{x^10,1}, so the answer does not depend on which one the paper means [written; the Schur dimension is 68 for all 728 values of t by computation, run 50552353549].

**Other notions of equivalence.** Over F_3, monomial equivalence also covers semilinear equivalence and full Hamming equivalence of these linear codes [written].

**In plain words.** The paper builds ternary codes of length 243 from planar functions. Two of them, one from a recently found sporadic planar trinomial F1 and one from the classical Gold function x^10, have the same length, dimension, minimum distance and full weight enumerator. The paper knew that F1 and x^10 are not CCZ-equivalent as functions, but it could not tell whether the codes themselves are the same up to reordering the coordinates, and it named that question open. Multiplying codewords coordinate by coordinate and taking the span gives a larger code, the Schur square. Reordering the coordinates, or scaling them by ±1, cannot change its dimension. For the Gold code it is 68 and for the sporadic code it is 71, so the codes are not equivalent.

## The statement

Read from the rendered pages of arXiv:2612.21407v1.

- Section IV-E, "Reproducibility and equivalence", page 21: "We use SageMath to construct trace generator matrices for the one- and two-layer quartic codes in Example 18, the one-layer sporadic code in Example 20, and the codimension-two Gold code in Example 22. […] For the quartic and square-function codes over F_81, we encode the coordinates and nonzero codewords as colored graphs. The two one-layer [27, 8, 12] codes are permutation equivalent, and both permutation automorphism groups have order 216. For the two-layer [54, 9, 27] codes, the group orders are 54 for the quartic code and 216 for the square-function code. These orders rule out permutation equivalence. The equivalence of the sporadic and Gold [243, 12, 144] codes remains open."
- After Example 20, page 20: "The sporadic polynomial F1 represents a new CCZ class. The code in Example 20 nevertheless has the same parameters and weight enumerator as the Gold code with (m, k) = (6, 2). To decide code equivalence in this case, further invariants or an equivalence test are needed."
- Section VI, Conclusion, page 24: "Determining the eight counts for further families and deciding whether the sporadic and Gold codes are equivalent remain open problems."

The only notion of code equivalence the paper uses is permutation equivalence.

**Definitions** (Section III-A, page 5; Section IV-C, page 20; Corollary 15, page 17).

- q = 3^m with m = 6, and K = F_3[X]/(X^6 + X + 2), where α is the class of X. α has multiplicative order 728, and ρ = α^91 lies in F_9 and has order 8.
- The sporadic planar trinomial is F1(x) = ρx^30 + x^10 + x^2. The Gold function with (m, k) = (6, 2) is G(x) = x^{3^2+1} = x^10.
- Tr is the absolute trace from K to F_3. For t ∈ K^*, the affine trace hyperplane is H_t = {x ∈ K : Tr(tx) = 1}, with |H_t| = 243.
- Definition 3: C_{F,t} = {(Tr(ax + bF(x)))\_{x ∈ H_t} : a, b ∈ K}.
- Example 20: "For t = 1, the code C_{F1,1} is a [243, 12, 144] ternary code with weight enumerator 1 + 10530z^144 + 136242z^153 + 236436z^162 + 139158z^171 + 9072z^180 + 2z^243."
- Corollary 15 gives the Gold codes C_{x^{3^k+1},t} the same parameters and weight distribution "for every t ∈ F_q^*".

**The statement proved.** Let C_S = C_{F1,1} and C_G = C_{x^10,1}. There is no permutation σ of the 243 coordinates and no scalars s_1, …, s_243 ∈ F_3^* such that c ↦ (s_i c_{σ^{-1}(i)})\_i maps C_S onto C_G, and none maps C_G onto C_S [Lean, for the span of the 12 generator rows; that this span is C_{F,1} is written plus computation, run 50552353549]. In particular, C_S and C_G are not permutation equivalent [Lean, same proviso].

## The argument

**1. The invariant.** A monomial map c ↦ DPc, with P a permutation matrix and D an invertible diagonal matrix, sends a coordinatewise product c ⊙ c' to (DPc) ⊙ (DPc') = D²P(c ⊙ c'). So it maps the Schur square of a code C onto D²P applied to the Schur square of C, and D²P is injective. The two Schur squares therefore have the same dimension [Lean, `finrank_schurSq_map`, for any field and any length]. Over F_3, D² = I, so even the Schur square itself is carried by the permutation alone, but the proof does not need this.

**2. The two dimensions.** Each code is spanned by 12 rows, (Tr(α^i x))\_{x ∈ H_1} and (Tr(α^i F(x)))\_{x ∈ H_1} for i = 0, …, 5. So its Schur square is spanned by the 78 products of two rows [Lean, `schurSq_span`].

- For the Gold code, every one of the 78 products lies in the span of at most 68 vectors, each itself a product of two rows, so the dimension is at most 68 [Lean, `schurSq_gold_le`].
- For the sporadic code, 71 of the products are linearly independent, so the dimension is at least 71 [Lean, `schurSq_spor_ge`].

Since 68 < 71, no monomial map carries one code onto the other in either direction.

**3. From the row span to the paper's code** [written]. Write a = Σ a_i α^i and b = Σ b_i α^i with a_i, b_i ∈ F_3. Tr is F_3-linear, so Tr(ax + bF(x)) = Σ a_i Tr(α^i x) + Σ b_i Tr(α^i F(x)). Hence the span of the 12 rows is the paper's C_{F,1}. In Lean, the F_3-linearity of the trace is kernel-checked on all 729 elements of K (`tr_linear`). The F_3-bilinearity of the explicit multiplication is read off its defining formula and is not formalized. An independent computation closes the gap without using linearity (run 50552353549; script not in the repository). For each code it evaluated Tr(ax + bF(x)) directly for all 729² pairs (a, b). This gave 531441 distinct words, and they were exactly the words of the span of the 12 rows used in Lean.

**4. Which Gold code** [written]. For G(x) = x^10 and c ∈ K^*, the map x ↦ cx sends H_{tc} onto H_t, since Tr(t · cx) = Tr(tc · x). It turns the word (Tr(ax + bG(x)))\_{x ∈ H_t} into the word (Tr(acy + bc^10 G(y)))\_{y ∈ H_{tc}}, and (a, b) ↦ (ac, bc^10) is a bijection of K². So C_{G,tc} is a coordinate permutation of C_{G,t}, and all Gold codes C_{x^10,t} are permutation equivalent. The same computation found Schur dimension 68 for all 728 values of t (run 50552353549).

**5. Semilinear and Hamming equivalence** [written]. Aut(F_3) is trivial, so semilinear equivalence is monomial equivalence. For full Hamming equivalence, allow a coordinate permutation together with an arbitrary bijection of {0, 1, 2} in each coordinate. If such a map φ sends one linear code onto another, then φ(0) is a codeword of the target. Composing φ with translation by −φ(0) gives a map that still sends the code onto the target and fixes 0. A bijection of F_3 that fixes 0 is x ↦ x or x ↦ 2x, so the composite is monomial. Hence the codes are not Hamming equivalent either.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). `SporadicGold/Main.lean` is byte for byte the file compiled in run 50548885448.

**The model.**

- K is explicit arithmetic on six coefficients in {0, 1, 2}. Multiplication is the polynomial product reduced by X^6 = 2X + 1.
- The kernel checks that X has multiplicative order exactly 728 (`X_order`). It also checks that z + z^3 + z^9 + z^27 + z^81 + z^243 lies in F_3 for every z (`traceK_in_F3`), and `tr` reads it off.
- H_1 is the list of the 243 elements with trace 1, in increasing order of the code c0 + 3c1 + … + 243c5 (`Hc`). The order of the coordinates does not affect any equivalence question.
- `code F` is the F_3-span in (ZMod 3)^243 of the 12 rows `genRow F i`, which are computed from the field model.

**The formal statement** (`SporadicGold/Main.lean`):

```lean
def rho : K := K.pow K.X 91
def F1 (x : K) : K := K.add (K.add (K.mul rho (K.pow x 30)) (K.pow x 10)) (K.pow x 2)
def Gold (x : K) : K := K.pow x 10
def Hc : List ℕ := (List.range 729).filter (fun n => K.tr (K.ofCode n) == 1)
def codeRow (F : K → K) (i j : ℕ) : ℕ :=
  if i < 6 then K.tr (K.mul (K.pow K.X i) (xAt j)) else K.tr (K.mul (K.pow K.X (i - 6)) (F (xAt j)))
def code (F : K → K) : Submodule (ZMod 3) V := Submodule.span (ZMod 3) (Set.range (genRow F))

def monoMap (σ : Equiv.Perm (Fin n)) (s : Fin n → R) : (Fin n → R) →ₗ[R] (Fin n → R)  -- c ↦ (s i * c (σ.symm i))_i

theorem sporadic_gold_not_monomially_equivalent :
    (¬ ∃ (σ : Equiv.Perm (Fin 243)) (s : Fin 243 → ZMod 3), (∀ i, s i ≠ 0) ∧
      (code F1).map (monoMap σ s) = code Gold) ∧
    (¬ ∃ (σ : Equiv.Perm (Fin 243)) (s : Fin 243 → ZMod 3), (∀ i, s i ≠ 0) ∧
      (code Gold).map (monoMap σ s) = code F1)

theorem sporadic_gold_not_permutation_equivalent :
    ¬ ∃ σ : Equiv.Perm (Fin 243), (code F1).map (permMap σ) = code Gold
```

**Certificates.** The literal data in the file were produced by a Python script on the repository's sandbox workflow (run 50546097618). They are the list `HcLit` of H_1, the packed rows `RS` and `RG`, and the certificates `bG`, `certG`, `selS` and `invS`. The kernel re-checks every literal by evaluation (`decide +kernel`, about 200 s), so none of them is trusted.

- `Hc_eq`, `checkRows_S` and `checkRows_G` tie the packed rows to the field-model definitions, entry by entry.
- `checkCertG` and `coverG` express every product of two Gold rows as an F_3-combination of 68 listed products.
- `checkInv` takes 71 products of sporadic rows and their values at 71 pivot coordinates, and exhibits a linear map to F_3^71 (given by those coordinates and a 71 × 71 matrix N) that sends the 71 products to the standard basis, so they are linearly independent; the kernel needs only that, not that N is the inverse of a pivot submatrix.

**The theorems.**

| Theorem | What it proves |
|---|---|
| `X_order` | α has multiplicative order 728, so X^6 + X + 2 is primitive and K is F_729 |
| `traceK_in_F3`, `tr_linear` | the trace lands in F_3, and it is F_3-linear in coordinates, on all 729 elements |
| `finrank_schurSq_map` | a monomial map with nonzero scalars preserves the dimension of the Schur square, over any field |
| `schurSq_bounds` | dim(C_G * C_G) ≤ 68 and dim(C_S * C_S) ≥ 71 |
| `sporadic_gold_not_monomially_equivalent` | the statement above, in both directions |
| `sporadic_gold_not_permutation_equivalent` | the case s = 1, the paper's notion |

**Audit.** `SporadicGold/Audit.lean` fails the build on `sorryAx` or on any axiom other than the standard three, for the seven theorems in the table. No proof uses `native_decide`.

The original file compiled in the repository's Lean sandbox on December 19, 2026 (run 50548885448, exit 0, with `#print axioms` in place of the audit):

```
'SporadicGold.sporadic_gold_not_monomially_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound]
'SporadicGold.sporadic_gold_not_permutation_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound]
'SporadicGold.schurSq_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'SporadicGold.X_order' does not depend on any axioms
'SporadicGold.traceK_in_F3' does not depend on any axioms
'SporadicGold.tr_linear' does not depend on any axioms
[exit 0]
```

The package's two modules, `Main` and `Audit`, also compiled concatenated as one file in the same sandbox (run 50556601886, December 19, 2026, exit 0). Besides the six `#print axioms` lines of `Main`, which repeat the output above, it printed:

```
SporadicGold.sporadic_gold_not_monomially_equivalent depends on: [propext, Classical.choice, Quot.sound]
SporadicGold.sporadic_gold_not_permutation_equivalent depends on: [propext, Classical.choice, Quot.sound]
SporadicGold.schurSq_bounds depends on: [propext, Classical.choice, Quot.sound]
SporadicGold.finrank_schurSq_map depends on: [propext, Classical.choice, Quot.sound]
SporadicGold.X_order depends on: []
SporadicGold.traceK_in_F3 depends on: []
SporadicGold.tr_linear depends on: []
[exit 0]
```

The package's own Lake build, with the repository's other Lean, passed in `lean.yml` run 50560193540 (December 19, 2026), its audit printing only the three standard axioms (or none) for all seven audited theorems.

**Planted defects.** Altered copies were compiled in the same sandbox, and every one failed, as it should. A failing proof shows only that the proof depends on the change. That each altered statement is false comes from the reason given.

- **A stronger Schur bound demanded, in the package file.** In `schurSq_bounds`, the sporadic lower bound was changed from 71 to 72 (run 50556557898, exit 1). Lean rejects the proof with a type mismatch (`71 ≤ …` given, `72 ≤ …` expected). The audit then stops the build with "SporadicGold.schurSq_bounds depends on sorryAx, which is not one of propext, Classical.choice, Quot.sound". The altered statement is false: the exact dimension is 71 (by computation; see [Computations](#computations)).
- **The Gold code inequivalent to itself, in the package file.** In `sporadic_gold_not_monomially_equivalent`, the second conjunct was changed to say that no monomial map carries C_G onto C_G (run 50556491132, exit 1). Lean stops at the altered theorem ("maximum recursion depth has been reached"), and the audit fails the build on `sporadic_gold_not_permutation_equivalent`, which depends on it. The altered statement is false: the identity map (σ = id, s = 1) carries C_G onto itself.
- **The sporadic code not permutation equivalent to itself, in the package file.** `sporadic_gold_not_permutation_equivalent` was changed to say that no permutation carries C_S onto C_S (run 50556490968, exit 1). Lean stops at the altered theorem with the same recursion-depth error. The altered statement is false: σ = id works.

In neither of the last two runs does the audit flag the altered theorem itself: after this kind of error Lean did not add it with `sorryAx`, so the audit reports it as depending on no axioms. A Lake build fails on any error, so these defects are still caught.

Three earlier defects target the certificate data rather than the statements:

- **One certificate coefficient changed** (run 50548166544, exit 1): the kernel rejects `checkCertG`.
- **One trit of a sporadic row changed** (run 50548166475, exit 1): `checkRows F1 RS` and `checkInv` evaluate to false.
- **The codes swapped** (run 50548166679, exit 1): the sporadic independence certificate fails on the Gold rows.

These three defects were cut from an earlier full version (run 50548166791, exit 0). It differs from the final file only by `tr_linear` and two header comment lines.

## Computations

These exact computations ran on the repository's sandbox workflows. They are supporting evidence, not part of the Lean proof, and their scripts are not in the repository.

- **Independent recomputation** by the reviewer (run 50552353549), written from the paper's definitions and not from the scripts that made the Lean data. It builds the field from an exp/log table, where the Lean file uses direct polynomial products.
  - It confirms that X is primitive, that the trace lands in F_3, and that ρ = α^91 has order 8 and lies in F_9.
  - It confirms that F1 and x^10 are planar on K, checked for all 728 shifts.
  - H_1 equals the Lean list, and the 12 Lean rows of each code equal the rows recomputed there, digit by digit.
  - The direct enumeration of step 3 gives the span equality for both codes.
  - Both weight enumerators equal Example 20's exactly.
  - The Schur square dimensions are 71 for the sporadic code and 68 for the Gold code.
- **The lead's own runs.** Run 50544928440 gave Schur square dimensions 71 and 68 and Schur cube dimensions 188 and 176. Runs 50544473409 (generator matrices) and 50544881561 (direct enumeration over all (a, b), no generator matrix) both reproduce the weight enumerator of Example 20.
- **A second invariant.** For each pair of coordinates, count the weight-144 supports that contain both. The two codes give different pair-degree histograms (runs 50544473409, 50544881561 and 50552353549). Both codes have 5265 supports, and every coordinate lies in 3120 of them. The sporadic code has 15 distinct pair degrees, from 1821 to 1866. The Gold code has 11, from 1821 to 1875, with 1458 pairs at 1875. This invariant is not used in Lean.
- **Other sporadic codes.** With ρ = α^91, the Schur dimension of C_{F1,t} over all 728 values of t is 70 (12 values), 71 (284) or 72 (432), never 68. So no one-layer sporadic code at any t is monomially equivalent to a Gold code (run 50552353549). The paper ties its coefficient to "a primitive element of F_9 obtained from Magma's field generator". At t = 1, all four primitive elements of F_9 (α^91, α^273, α^455, α^637) give Schur dimension 71 (same run). So the conclusion does not depend on which of them the paper's Magma model produces.

## What is not claimed

- **Not the method.** The dimension of the Schur square (the square code) is a standard distinguisher in coding theory and code-based cryptography. What is new here is its application to this pair of codes, not the method.
- **Not everything in Lean.** Lean proves the statement for the span of the 12 generator rows computed from the field model. That this span is the paper's C_{F,1} is a written step plus computation. The independence of the Gold code from t and the reduction of semilinear and Hamming equivalence to monomial equivalence are written. The exact dimensions 68 and 71, the pair-degree histograms, the sporadic codes at t ≠ 1 and the other choices of ρ are computation only. That is why the folder's Lean coverage is marked partial.
- **Not CCZ equivalence.** That F1 and x^10 are CCZ-inequivalent is the paper's statement, citing Andreoli, Budaghyan, Coulter, Haukenes, Kaleyski and Piccione. It is not used here. Nor does it settle code equivalence by itself, in our reading [written]: for a Dembowski–Ostrom F, C_{F,1} is essentially the extended code of a different function, F restricted to the hyperplane ker Tr, and the paper itself knew of the CCZ inequivalence and still called the question open.
- **Not fully checked.** One independent reviewer (Claude Opus 5.5) checked the formal statement against the paper and checked the invariance proof. The reviewer also verified that the compiled bytes match the files and independently recomputed the data. The reviewer did not re-derive the kernel certificates by hand; the kernel checks them. A further Claude Opus 5.5 agent then made the adversarial hand check of the Lean mathematics (every step proves what this README claims; the two certificate descriptions above were made exact after it) and a journal search on OpenAlex (18 queries) and Crossref (10 queries plus the paper's 25 references), which found no prior proof that these two codes are inequivalent. No human has checked the result.
- **Not refereed.**

## Prior work checked (December 19, 2026)

We found no record of this answer. No search proves novelty.

- **The source.** arXiv lists v1 only (December 14, 2026), with no comments or journal reference. DataCite lists DOI 10.48550/arXiv.2612.21407 with no citations, and Semantic Scholar lists none. OpenAlex at first returned errors; a later search there (18 queries) and on Crossref found nothing relevant, and OpenAlex lists no works citing the five-day-old preprint.
- **GitHub.** Code and issue searches for the identifier, "2612.21407v1" and the title found only a feed mirror that lists the abstract.
- **the-omega-institute/trureturing.** Its issues and pull requests (all states) were searched for the identifier, the title, the authors' names, "sporadic planar trinomial", "sporadic Gold ternary", "Gold code equivalence" and "243 12 144". Its default and `dev` branches were searched for the identifier, "sporadic Gold", "planar trinomial", the authors' names and "Schur square". Nothing relevant was found. The repository's other branches were not searched inside. A bare-identifier issue search there was shown to miss an issue whose title contains another arXiv identifier, so these empty results are evidence of absence only to that extent.
- **Literature.** An alphaXiv search on Gold codes, planar functions, Schur squares and code equivalence found nothing about this pair. Journal literature beyond these indexes was not searched.

## Credit

The codes, the open question, the weight enumerators and the field model are due to Haibo Liu, Keli Pu and Qunying Liao. The sporadic planar trinomial is due to S. Andreoli, L. Budaghyan, R. Coulter, A. Haukenes, N. Kaleyski and E. Piccione (*On a classification of planar functions in characteristic three*, Cryptography and Communications 17 (2025)). Claude Opus 5.5 (Anthropic) agents found the invariants (the Schur square and the pair-degree histogram) and wrote the Lean proof. An independent Claude Opus 5.5 (Anthropic) agent checked the statement, the Lean bytes and the invariance argument. It also recomputed the codes and the dimensions with separate code and searched for prior work. The folder was assembled with Claude Opus 5.5 (Anthropic). No human has checked the result. Not refereed.
