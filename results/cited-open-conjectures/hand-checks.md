# Hand checks of four claimed counterexamples

State on December 2, 2026. Seven runs in `targets/` reported a verified counterexample: c0035, c0105, c0110 and c0061, then, added later, c0399, c0413 and c0599. Each was checked again by hand, as follows:

- The statement was read from the rendered page of the PDF, never from a text layer. This was done for the citing paper and, where it could be reached, for the original source. Page numbers are the printed page numbers.
- The witness was recomputed by a new script written from the definitions. The run's own `e*/` code was not reused, and the check used a different method wherever one was available.
- Every script ran on GitHub Actions, through `drive.py sandbox` (300 s) or `drive.py search` (25 min), with the network off. None ran on a local machine.
- Novelty was checked in four places:
  - the arXiv version history;
  - lefttosolve.com/p/arxiv-<id>;
  - the repository github.com/lefttosolve2/open-math-agents (files and pull requests);
  - a web search for the conjecture together with "counterexample", including whether the original authors or later papers had already reported a failure.

Verdicts:

- **HOLDS:** a genuine, non-degenerate refutation of the statement as posed.
- **HOLDS-WEAK:** true only for a literal or paraphrased wording, or degenerate.
- **FAILS:** the witness is wrong, or the statement was misread.
- **KNOWN:** the failure is already in the literature.

| Run | Conjecture, where cited | Verdict |
|---|---|---|
| c0035 | De Loera–McAllister stretching conjecture (DM06 Conjecture 4.7), cited as Conjecture 1 of 2610.42038v2 | KNOWN: github.com/Javiops/conjeturas-resultados, results/de-loera-mcallister-ehrhart-positivity/, first commit December 1, 2026, 08:16 UTC (439bc2ec). It has the same C₃ triple, with Lean and a B₄ example. Our C₄ witness and the check otherwise stand. |
| c0105 | Atashpendar et al.: alternating received words maximize the posterior entropy, cited in §1 of 2611.01064v1 | KNOWN (the same word and length were posted on November 19, 2026, in the public repository mxym/math, pull request #158; also refutes the citing paper's own Conjecture 6.2) |
| c0110 | Saegusa's conjecture, as Conjecture 23 of 2610.36127v1 | KNOWN by complementation (arXiv:2610.39461v1, Theorem 1.3 with Construction 5.1 and Lemma 5.2, at k = 48; that paper does not mention Saegusa); Saegusa's original not read |
| c0061 | Stanley's strengthening of Makhlin's MathOverflow question, cited in §1.3 of 2610.41155v1 | HOLDS-WEAK (refutes the citing paper's paraphrase only, not the conjecture Stanley made) |
| c0061-r2 | Stanley's conjecture in Makhlin's n-variable form (MathOverflow 190646), the corrected statement | HOLDS (λ = (10,8,6,4,2,0) in six variables: coefficient −t¹¹ on s_(6,6,6,4,4,4); nothing earlier found) |
| c0061-p1 | Stanley's n-variable conjecture, second witness | HOLDS (n = 12, coefficient −2 at t⁵² recomputed) |
| c0168-r1 | Cazenave Conjecture 2 (#20829), λ₂ ≤ µ₁ − 2, from arXiv:2611.03879v1 | KNOWN (Van Ness, November 28, 2026; Wang–Zhu, dated November 27, 2026; both with 11-vertex counterexamples, and Wang–Zhu with a family at every order ≥ 11) |
| c0467-r1 | Stapledon, Equivariant Ehrhart theory (arXiv:1003.5875v3), Conjecture 12.2, cited in 2610.17988v1 Remark 8.9 | HOLDS (G = S₃ × C₅: φ[t] effective, φ[1] not a permutation character; no earlier refutation found) |
| c0084-r2 | Boe–Graham strengthened parabolic Lookup Conjecture [BG03, Conj. 1.2], as paraphrased in 2611.33572v1 §1.2 | HOLDS-WEAK (true only if the upward neighbours must themselves lie in M_J; in the parabolic Bruhat graph the coset of z is a neighbour of x with defect 1; BG03 itself could not be read) |
| c0202-p1 | Degni–Drisko, Gray-ordered binary necklaces (EJC 14 (2007) #R7), Conjecture 3.12 | FAILS (misreading: the predecessor x = (0¹⁸1)² is a power of an odd prime Gray necklace, the exception the conjecture makes) |
| c0120-r1 | Chen, arXiv:2601.21496, Conjecture 5.11(1) (= Conjecture 1.1(1) of 2610.09312v3): cluster monomials of type A_n, n ≥ 4, are log-concave and unimodal | HOLDS (A₇, M = p₂₉p₃₇¹⁴ in a non-fan seed; slice 189189, 93522, 48048; also answers Question 8.2 negatively; no earlier record) |
| c0084-r4 | as c0084-r2 | HOLDS-WEAK (the same F₄ witness as r2, in other notation; correction written to `targets/c0084/statement-corrected.md`) |
| c0399 | Chin's Conjecture 1.2 (red mutations = h_Γ·n), cited in 2610.02548v1, posed in 2510.18031 | FAILS: not a counterexample (the witness is a nongeneric labeling, which the definitions exclude) |
| c0399-r2, c0399-p1 | Chin's conjecture, corrected statement (generic labelings) | HOLDS-WEAK (generic, but each witness is a disjoint union of two tensor products whose periods differ; every component satisfies the conjecture exactly) |
| c0413 | Elhamdadi–Nunez–Singh Conjecture 6.2 (integral quandle-ring idempotents have augmentation 1), cited as Conjecture 1.2 of 2610.20306v1 | HOLDS |
| c0599 | Petingi–Rodríguez Conjecture 10 (ν-min regular graphs stable under adding K_{d+1}), cited in 2610.36127v1 | KNOWN (arXiv:2610.39461v1, Theorem 1.3 and Construction 5.1, the same graph and bound) |
| c0522 | Lou–Yu conjecture on the minimum degree of minimally k-extendable graphs with ν ≤ 4k, cited as Conjecture 1.1 of 2611.22690v1 | FAILS: not a counterexample (the witness, three disjoint edges, is disconnected; k-extendable graphs are connected by the standard definition, which the citing paper relies on) |
| c0121-r2 | Chen, arXiv:2610.09312v3, Conjecture 1.1(2) / Question 8.2 (seed independence), and with it the unimodality half of Chen's Conjecture 5.11(1) (arXiv:2601.21496) | HOLDS (A₇, M = p₁₈¹⁹p₃₆: a positive slice 27C, 26C, 27C, with C = 5,370,856,920, that falls and then rises, so it is not unimodal; M is a single monomial in the comparison seed; no earlier record) |
| c0121-r3 | Chen, arXiv:2610.09312v3, Conjecture 1.1(2) / Question 8.2, and the unimodality half of Chen's Conjecture 5.11 (arXiv:2601.21496) | HOLDS (redundant): the same M = p₁₈¹⁹p₃₆ in the same seed as c0121-r2; its slice 157,966,380·(120, 116, 119) is one of the three non-unimodal slices already listed for c0121-r2 |
| c0121-r4 | Chen, arXiv:2610.09312v3, Conjecture 1.1(2) / Question 8.2, and the unimodality half of Chen's Conjecture 5.11 (arXiv:2601.21496) | HOLDS (redundant in substance): a different monomial p₂₉p₃₇p₀₂²⁸p₇₉⁴ (degree 34) and non-fan seed, recomputed; slice 62,790·(2728, 2697, 2755) in the p₀₅ direction; the same mechanism as c0121-r2, and no smaller |
| c0121-r5 | Chen, arXiv:2610.09312v3, Conjecture 1.1(2) (log-concavity part) / Question 8.2 | HOLDS (redundant): type A₉ (12-gon), M = p₀₅¹⁴p₁₄p₅₇²p₇₉, a decreasing row 1716·(60, 15, 4) that fails log-concavity only; seed dependence of log-concavity is already shown in A₇ by our merged witnesses |
| c0115-r1 | Bhunia–Fernández-Córdoba–Vela–Villanueva rank-and-kernel conjecture (Des. Codes Cryptogr. 92 (2024), "for any t ≥ 3 and p prime"), cited in §9 of 2610.18409v1; corrected statement | KNOWN in substance: the pair H^{3,4,0} and H^{2,1,2,2} (p = 2, t = 16, both with rank 51 and kernel dimension 8, inequivalent) is correct, but Wang–Shi, arXiv:2610.34730v2 (November 19, 2026), already exhibit inequivalent same-s pairs with equal rank and kernel at t = 33 and t = 21 without naming the conjecture; our pair is smaller and crosses s |

One item holds outright, with no prior record found so far: c0413. Four are already known: c0599 and c0110 from arXiv:2610.39461v1 (c0110 by complementation), c0105 from a public repository note (mxym/math), and c0035 from another (Javiops/conjeturas-resultados, December 1, 2026). The novelty status was re-checked on December 2, 2026. All checks were done by a non-specialist using exact computation, and none has been seen by the papers' authors or by a specialist. The scripts and their full outputs are kept outside the repository, in a session scratch folder. The numbers below are copied from those outputs.

## Verified by hand

- **c0035, arXiv:2610.42038v2 (Conjecture 1), originally De Loera and McAllister, arXiv:math/0501446v1, Conjecture 4.7.**
  - *Statement in the original.* Read from rendered page 15 of math/0501446v1: "Conjecture 4.7. (Stretching Conjecture) Given highest weights λ, µ, ν of a Lie algebra of type A_r, B_r, C_r, or D_r, let C^{nν}_{nλ,nµ} = f_i(n) if n ≡ i mod N (i = 1, …, N) be the quasi-polynomial representation of the stretched Clebsch–Gordan coefficient C^{nν}_{nλ,nµ}. Then the coefficients of each polynomial f_i are all nonnegative."
    - Page 14 defines e: ℤ_{>0} → ℤ_{≥0} by e(n) = C^{nν}_{nλ,nµ}, the multiplicity of V_{nν} in V_{nλ} ⊗ V_{nµ}.
    - So the conjecture is universal over all types A–D and all dominant triples. It concerns every coefficient of every constituent f_i, with t (that is, n) running over the positive integers and no shift.
  - *Statement in the citing paper.* Rendered page 4 of 2610.42038v2 says the same thing in the notation t ↦ c^{tµ}_{tλ,tν}, with Definition 1.4 on page 3.
    - The paper is co-authored by McAllister. It states the conjecture as open in November 2026 and refutes only its extension to G₂ (Example 1.6).
    - Version 1 (October 30, 2026, rendered page 4) and version 2 (November 4, 2026) both carry the conjecture with the same wording.
  - *Witness.* Type C₄ in e-coordinates, with ρ = (4, 3, 2, 1). The three dominant weights are:
    - the tensor factors λ = (5, 5, 5, 5) = 5ω₄ and ν = (11, 10, 8, 6);
    - the target µ = (15, 10, 10, 10).
  - *Recomputation.* Weight multiplicities of V_{tλ} came from Freudenthal's formula, and the tensor multiplicities from the Brauer–Klimyk sum over the 384 elements of W(C₄). This is a different method from the run's Steinberg/Kostant computation.
    - Controls: the multiplicities of V_λ sum over Weyl orbits to Weyl's dimension. The full decompositions of three small products satisfy Σ c·dim = dim·dim: 6720, 2494800 and 3737448.
    - Results for t = 1, …, 13 were 0, 4, 1, 10, 4, 20, 10, 35, 20, 56, 35, 84, 56 (the search runner, 881 s). Swapping the two factors gives the same values at t = 1 and 2.
    - These match the run's closed form: C((t+3)/2, 3) for odd t, and C(t/2+3, 3) for even t.
  - *A certificate that needs no closed form.* Three computed values, c(1) = 0, c(2) = 4 and c(3) = 1, already refute the conjecture.
    - Nonzero tensor multiplicities form a semigroup. Since c(2) > 0 and c(3) > 0, c(t) > 0 for every t ≥ 2.
    - For any quasi-period N, the constituent f₁ therefore satisfies f₁(1) = 0 and f₁(1 + N) > 0. So f₁ is not the zero polynomial.
    - A nonzero polynomial with all coefficients nonnegative is positive at t = 1. Hence f₁ has a negative coefficient.
    - This argument uses neither the quasi-period bound nor the degree of the constituent.
    - 2610.42038v2 attributes to DM06 a proof that the minimum quasi-period is at most 2, citing "[DM06, Proposition 1.2]". The arXiv version I read (math/0501446v1) has no such proposition, so it must be in the journal version, which I did not read. The certificate does not need it.
  - *The closed form.* I checked the run's derivation step by step and found it correct.
    - In Steinberg's formula only permutations survive, because a sign flip lowers the coordinate sum by at least 2(5t + 1) > 10t.
    - The S₄ sum on the λ side cancels the type-A part of the partition function.
    - Littlewood's identity ∏_{i≤j}(1 − x_i x_j)^{-1} = Σ s_{even-row partitions} then gives c(t) = [s_γ](s_{(5t)} · Σ_b s_b), with γ = (6t, 5t, 3t, t).
    - By Pieri's rule this counts even-part b with γ/b a horizontal strip, which is the stars-and-bars count above. The count was enumerated directly for t ≤ 25 and agrees with the binomials.
    - The odd constituent is (t − 1)(t + 1)(t + 3)/48 = (t³ + 3t² − t − 3)/48, so both the linear and the constant coefficient are negative.
  - *Verdict: HOLDS.* The witness is non-degenerate: all weights are dominant and the multiplicities are genuine. It refutes the conjecture as posed for type C.
    - What it exploits is a saturation failure at odd t (c(1) = 0 but c(3) = 1). DM06, page 15, says the B₂ example of Kapovich–Leeb–Millson (zero at odd t, one at even t) does not contradict the conjecture.
    - Their example is zero on a whole residue class. This one is zero at t = 1 and nonzero at t = 3, in the same class.
  - *Novelty.* Searched December 2, 2026:
    - Only version 1 of math/0501446 exists.
    - lefttosolve.com/p/arxiv-2610.42038 returns 404, and no `statements/arxiv-2610.42038.lean` exists in open-math-agents (contents API: Not Found). No pull requests mention the id.
    - A web search for the stretching conjecture with "counterexample" or "negative coefficient" in types B/C/D found nothing.
    - King, "Stretched Newell–Littlewood coefficients" (arXiv:2101.00984), rendered page 10, says the positivity of the coefficients of P_e(t) and P_o(t), "first proposed by De Loera and McAllister in Conjecture 4.7", is supported by data but "far from being proved". He reports no failure.
    - His coefficients equal type-C multiplicities only in high rank (page 26). This witness is in rank 4 with ℓ(λ) + ℓ(ν) = 8, outside that range.
    - A search for a B/C/D triple with c(1) = 0 and c(odd) > 0 in the saturation literature found none. If one exists, the semigroup argument above would already have refuted the conjecture, and the verdict would become KNOWN.
  - *Adversarial check (added on December 2, 2026, at the coordinator's request).* The refutation is elementary, so I asked why De Loera and McAllister would have missed it.
    - *Versions read.* math/0501446 has only version 1, and the copy on De Loera's UC Davis page is the same 21-page January 2005 text. The journal version (Experimental Mathematics 15 (2006), 7–19, doi:10.1080/10586458.2006.10128948) could not be fetched: Taylor & Francis and Project Euclid serve a bot wall.
    - *Nothing in the wording excludes the witness.*
      - Conjecture 4.7 (page 15) covers any "highest weights λ, µ, ν" of type A_r–D_r.
      - It claims nonnegativity of "the coefficients of each polynomial f_i" in the plain variable n. There is no genericity, saturation, polynomial-case or shifted-variable condition.
      - Page 14 defines e(n) for every n ≥ 1 as the Ehrhart quasi-polynomial of the BZ polytope. That count is exact for all n ≥ 1, not only for large n.
      - Figures 5–7 (pages 17–19) print the constituents in the monomial basis of n.
      - Even under a "large n only" reading, the C₄ witness fails. Its odd constituent (t − 1)(t + 1)(t + 3)/48 is proved for every odd t by the Pieri count, not inferred from t = 1.
    - *The authors considered saturation failures and kept them in scope.* Page 15 discusses the Kapovich–Leeb–Millson B₂ triple (0 for odd n, 1 for even n). It says the conjecture "is not contradicted by the failure of the saturation property … it is possible for them to evaluate to zero for some nonnegative integer while still having all nonnegative coefficients."
      - That remark only allows a constituent that vanishes identically.
      - The witness is a zero inside a nonvanishing constituent (c(1) = 0, c(3) = 1). The paper does not address this case.
    - *How the authors read it today.* McAllister co-authored 2610.42038v2. Its Example 1.6 (page 4) declares the G₂ analogue false because the t ≡ 1 mod 6 constituent is t/6 − 1/6: zero at t = 1 and positive at t = 7.
      - That is exactly the mechanism used here, so our reading is the authors' reading.
      - The paper calls Conjecture 1 open for all classical types (page 4).
    - *No earlier triple of this shape was found.*
      - All 15 B₃, C₃ and D₄ triples in DM06's Figures 5–7 have c(1) > 0: the odd constituents have positive constant terms such as 75/128 and 3/4.
      - King (arXiv:2101.00984) lists the type-A-like saturation statement E(i) as open (page 3) and says on page 26 that "there is still room for a counterexample". His only zero examples, (1.12) on page 3 and (6.11) on page 26, vanish on every odd t.
      - So neither paper gives a B/C/D triple with c(1) = 0 < c(t) in a nonvanishing class.
    - *Why they could have missed it.* I ran an exhaustive search on the search runner (Freudenthal and Brauer–Klimyk, as above). It covered all triples with fundamental-weight coordinates at most 6 in B₂ and C₂, at most 3 in B₃ and C₃, and at most 1 in C₄.
      - Triples with c(1) = 0 < c(3): none in B₂, C₂, B₃ or C₄; 9 of 59621 triples in C₃.
      - All nine have λ = 3ω₃.
      - The smallest is λ = 3ω₃ = (3, 3, 3), ν = ω₂ + 2ω₃ = (3, 3, 2) and µ = 2ω₁ + 2ω₂ + ω₃ = (5, 3, 1) in e-coordinates. Here c(t) for t = 1, …, 21 is 0, 3, 1, 6, 3, 10, 6, 15, 10, 21, ….
      - The odd values fit (t² − 1)/8 at all 11 odd points, and the even values fit (t + 2)(t + 4)/8. The semigroup certificate applies as before: c(1) = 0, c(2) = 3, c(3) = 1.
      - This triple lies inside DM06's own C₃ range (entries up to 50, 60, 80). Such triples are rare, though (9 in 59621 here), and DM06 does not say how its "many hundreds" of B/C/D examples were chosen.
      - So the most likely explanation is sampling. That is an inference: the paper does not describe its selection.
    - *Outcome.* The verdict stays HOLDS. The same failure also occurs in a smaller C₃ triple. A C₃ counterexample with entries at most 3 is very elementary, which makes it more likely that someone has met it unpublished; the web search found nothing. This should be checked with McAllister before any headline.
  - *Novelty re-checked December 2, 2026 (second pass, at the coordinator's request).* Nothing changes; the verdict stays HOLDS.
  - *Novelty, third pass (December 2, 2026). The verdict changes to KNOWN.* The public repository github.com/Javiops/conjeturas-resultados ("Open conjectures settled with AI agents, verified in Lean", maintained by Javier Andrés García Martínez) has `results/de-loera-mcallister-ehrhart-positivity/`, first committed on December 1, 2026, at 08:16 UTC (commit 439bc2ec). It refutes Conjecture 4.7 with the same C₃ triple found above (Dynkin labels (0,1,2), (2,2,1) and (0,0,3); odd constituent (t² − 1)/8), using the same semigroup argument. It adds a B₄ triple and a Lean refutation (`lean/Conjeturas/Arxiv26104203801/`). I read only its README; I ran nothing. The C₄ witness of run c0035 is different but adds nothing essential.
    - Semantic Scholar lists no citations of 2610.42038. Of the citations of DM06 since June 2026, the only relevant one is Garber–Pak–Slonim, "On stretched Kostka polynomials" (arXiv:2611.18973, November 13, 2026). It is type A only: §8.1, rendered page 12, calls positivity of stretched Kostka and LR polynomials "the main open problem" and mentions no B/C/D failure.
    - An arXiv abstract search for stretched Clebsch–Gordan coefficients found nothing new.
    - A web search found no report of a negative coefficient in types B/C/D.
    - A GitHub issue and PR search for "De Loera McAllister stretching" and "stretched Clebsch-Gordan" found nothing relevant. It was rate-limited after those queries.

- **c0105, arXiv:2611.01064v1 (Ma and Zhang, posted October 31, 2026), §1. The conjecture is due to Atashpendar, Roscoe and Ryan (2015), as restated in arXiv:1802.00703v2.**
  - *Statement in the original.* Read from rendered page 2 of 1802.00703v2: "in the same work it is conjectured that the constant subsequences consisting of all 1's or all 0's … and the alternating 1's and 0's (i.e., x = 1010… and x = 0101…), minimize and maximize the said entropy, respectively."
    - The setting is on pages 1–2. A string y of length n, uniform a priori, passes through a deletion channel, and x of length m is received.
    - The posterior on the compatible y is proportional to the embedding count ω_x(y). The entropy is H_n(x) of that posterior, with no restriction on n or m.
    - Page 17 says "the original entropy maximization conjecture remains an open problem."
    - The conjecture is prose resting on experiments. Atashpendar's thesis (arXiv:2003.11663, printed page 44) shows the data behind it: n = 8 and m = 5 only.
  - *Statement in the citing paper.* Rendered page 1 of 2611.01064v1 gives the conjecture. Pages 2–3 define e(u, v), Φ_{D,k}, Z_{D,k} = 2^k·C(n + k, k) and H_{D,k}(y) = log Z − Φ/Z. Here n is the received length.
    - This is the same posterior as above, with m → n and n → n + k.
    - The paper proves the k = 2 case. Its own Conjecture 6.2 (page 11) reads: "For every n ≥ 1, the only maximizers of H_{D,3} are A_n and Ā_n." It rests on exhaustive checks for n ≤ 12 (Proposition 6.1, page 10).
  - *Witness.* n = 64, k = 3, with y = (01)^16 (10)^16. This is the alternating word with one doubled 1 in the middle. It is compared with A₆₄ = (01)^32.
  - *Recomputation.* A different method from the run's:
    - All distinct supersequences of length 67 were collected as a set: 50184 for each word.
    - e(y, x) was then recounted for each x by a subsequence-counting dynamic program.
    - Both totals equal 8·C(67, 3) = 383240.
    - Q = ∏ e^e was compared exactly through prime exponents.
  - *Results.* Q(y)/Q(A₆₄) = 3^28089 · 5^75 · 11^4158 · 13^65 · 17^4352 · 67^134 / (2^76566 · 43^258). The numerator has 77921 bits and the denominator 77966, so Q(y) < Q(A₆₄) and H_{D,3}(y) > H_{D,3}(A₆₄). This matches the run's certificate exactly.
    - Numerically H(y) = 15.5311827 and H(A₆₄) = 15.5310641 bits, a difference of 1.19 × 10⁻⁴ bits.
    - Control: an exhaustive search over all received words for n = 1, …, 9 returns exactly A_n and Ā_n as the maximizers. This agrees with Proposition 6.1(1).
    - For the family y_n = (01)^{n/4}(10)^{n/4}, the comparison with A_n is negative for n = 12, 16, …, 60. It turns positive between 60 and 64, and stays positive at n = 64, 68 and 72 (differences 1.19, 3.23 and 4.88 × 10⁻⁴ bits).
  - *Verdict: HOLDS.* The alternating word is not even a weak maximizer at n = 64, k = 3. This refutes the maximization half of the Atashpendar et al. conjecture, read as being for all lengths and all numbers of deletions.
    - It also refutes the first half of Ma and Zhang's own Conjecture 6.2.
    - Caveats:
      - The original is a prose conjecture drawn from one small example, so "for all n and k" is a reading, although the natural one.
      - The entropy gap is tiny.
      - The smallest failing length is unknown: Ma and Zhang certify n ≤ 12, and I checked only the middle-doubled family.
      - The k = 1 and k = 2 cases are theorems (Singhvi et al.; Ma and Zhang), so k = 3 is the first number of deletions at which it fails. Larger k was not tested.
  - *Novelty.* Searched December 2, 2026:
    - Only version 1 of 2611.01064 exists.
    - lefttosolve.com/p/arxiv-2611.01064 returns 404. Both `statements/arxiv-2611.01064.lean` and `proofs/arxiv-2611.01064.lean` return 404 in open-math-agents, and no pull request mentions the id.
    - The web search found only the k = 1 and k = 2 resolutions, and a preregistered k = 2 problem (the-omega-institute/trureturing issue #19173).
    - Atashpendar et al. (arXiv:1807.11609, page 10) still call the maximization open.
    - Nothing reports a failure of the alternating maximizer.
  - *Novelty re-checked December 2, 2026 (second pass). The verdict changes to KNOWN (public repository note, not a paper).* The same counterexample was published on November 19, 2026, by Yongxian Zhang (GitHub `mxym`), in the public repository mxym/math (pull request #158, "Three deletions: a 64-bit counterexample to alternating Shannon maximality", merged the same day; folder `research/three-deletion-entropy-counterexample/`).
    - It uses the same word (01)^16(10)^16 at received length 64 with three deletions, and gives the advantage as "strictly between 45/383240 and 46/383240 bits", consistent with the 1.19 × 10⁻⁴ bits found here.
    - It is presented as disproving the deletion half of Ma–Zhang's Conjecture 6.2. It is AI-assisted and not peer-reviewed, and I read only its README, SOURCES and pull-request text. I ran none of its code.
    - Separately:
      - the-omega-institute/trureturing issue #26534 (November 4, 2026) preregisters Conjecture 6.2 without a result;
      - Semantic Scholar lists no citations of 2611.01064;
      - arXiv has nothing newer on three-deletion entropy.

- **c0110, arXiv:2610.36127v1 (posted October 26, 2026), Conjecture 23, attributed to T. Saegusa, Discrete Math. 308 (2008) 4298–4303.**
  - *Statement as printed.* Read from rendered page 6: "Conjecture 23 (Saegusa [16]). In each nonempty set R_{n+k}(2n) where k ∈ {2, …, n − 1}, the graph E_{n−k} ∧ S(n + k, 2k) is trace-minimal." The definitions:
    - Page 6: "let S(n, d) be any trace-minimal graph in R_d(n)", where R_d(n) is the class of d-regular graphs on n vertices.
    - ∧ is the join (page 2), and E_n is the edgeless graph.
    - Page 5: G in R_d(n) is trace-minimal if (a_i(G)) ⪯ (a_i(H)) for every H in R_d(n). Here a_i = tr A^i and ⪯ is lexicographic order (Definition 13).
    - Remark 15 prints a₁ = 0, a₂ = m and a₃ = 6τ, where τ is the number of triangles. In fact a₂ = tr A² = 2m. The slip is harmless, because a₂ is the same for every graph in the class.
    - So a trace-minimal graph must minimize the number of triangles among graphs in its class.
  - *Saegusa's original.* ScienceDirect refused the request (HTTP 403, PII S0012365X07006760, also through the open-access link that Semantic Scholar lists), so Saegusa's own wording and range could not be read. The verdict is therefore against Conjecture 23 as printed in 2610.36127v1.
  - *Witness.* n = 72 and k = 23, so the class is R₉₅(144) and k is within {2, …, 71}.
    - H = K₄₈,₄₈,₄₈ minus the run's 72-edge perfect matching.
    - The conjectured graph is J = E₄₉ ∧ S, for any S in R₄₆(95). That class is nonempty, so S(95, 46) exists.
  - *Recomputation.*
    - H: the 72 omitted edges cover all 144 vertices once, every degree is 95, and the exact matrix traces are a₁, a₂, a₃ = 0, 13680, 642816. So τ(H) = 107136 = 48³ − 72·48.
    - J: for every 46-regular S on 95 vertices, J is 95-regular with a₂ = 13680. It has τ(J) = τ(S) + 49·2185 = τ(S) + 107065, since each of the 2185 edges of S forms a triangle with each of the 49 independent vertices.
    - So H precedes every J exactly when τ(S) > 71 for all such S.
  - *The universal bound τ(S) ≥ 78.* This comes from the run's argument, which I checked step by step:
    - Every cut of S leaves at least 2185 − 47·46 = 23 edges uncrossed. So S, and S with any three edges deleted, is not bipartite. Regularity is used here: K₄₇,₄₈ has minimum degree 47 and no triangle.
    - Minimum degree after deleting a triangle's edges is at least 44, which exceeds 2·95/5 = 38. A shortest odd cycle of length L ≥ 5 would be chordless, and an outside vertex can have at most two neighbours on it. That gives 44L ≤ 2L + 2(95 − L), which is impossible. This is the Andrásfai–Erdős–Sós bound. So there are two edge-disjoint triangles X₁ and X₂.
    - For each Xᵢ, the 92 outside vertices have 3·44 = 132 neighbours in Xᵢ in total. A vertex with r of them closes C(r, 2) ≥ r − 1 triangles on an edge of Xᵢ. With Xᵢ itself, that gives at least 1 + 132 − 92 = 41 triangles sharing an edge with Xᵢ.
    - A triangle in both families contains one edge from each of X₁ and X₂. Those two edges must meet at the single vertex X₁ and X₂ can share, so there are at most 2·2 = 4 such triangles, and neither Xᵢ is among them.
    - Hence τ(S) ≥ 82 − 4 = 78 and a₃(J) ≥ 6·(107065 + 78) = 642858 > 642816.
    - A simulated-annealing search over 46-regular S, run for context only, reached τ(S) = 561. It has no bearing on the bound.
  - *A family.* Take p even, H_p = K_{p,p,p} minus a perfect matching, n = 3p/2 and k = p/2 − 1.
    - H_p beats every E_{n−k} ∧ S exactly when τ(S) > 3p/2 − 1. The same argument gives τ(S) ≥ 2p − 18.
    - The argument's three conditions hold for every even p ≥ 36:
      - 2p − 18 > 3p/2 − 1 exactly when p > 34;
      - the Andrásfai condition 5(p − 4) > 2(2p − 1) exactly when p > 18;
      - the cut slack is p/2 − 1 > 3.
    - A recomputation of τ(H_p) = p³ − 3p²/2 and the three conditions for p = 30, …, 60 agrees: the bound wins exactly from p = 36.
    - So the conjecture as printed fails for every n = 3p/2 ≥ 54 with p even, k = n/3 − 1.
    - This is consistent with Lemma 17 of Ábrego et al. (page 6), because n = 144 ≤ µ(48, 46) ≈ 3277 + (3/2)τ₄₆(95). So no published lemma forces the join here.
  - *Verdict: HOLDS* against the statement printed in 2610.36127v1. The witness is non-degenerate: same class, and it is strictly smaller at the first differing trace a₃.
    - Caveat: Saegusa's paper could not be read. If the original restricts k, for instance to small k, the conjecture as Saegusa made it may be untouched.
    - The citing paper uses Conjecture 23 only conditionally, for small n (page 14: S(26, 18), S(44, 36), S(38, 30)). None of those uses is affected by this witness.
  - *Novelty.* Searched December 2, 2026:
    - Only version 1 of 2610.36127 exists.
    - lefttosolve.com/p/arxiv-2610.36127 returns 404. `statements/arxiv-2610.36127.lean` returns 404 in open-math-agents, and no pull request mentions the id. The check of `proofs/` was rate-limited.
    - A web search for Saegusa's conjecture and trace-minimal counterexamples found only 2610.36127 itself and the related arXiv:2510.02548, which does not mention the conjecture.
  - *Novelty re-checked December 2, 2026 (second pass, at the coordinator's request). The verdict changes to KNOWN, by complementation.* Chen, Gong, Lu, Tu and Yuan, arXiv:2610.39461v1 (October 29, 2026; only version; read on rendered pages 1–3 and 7, with the rest of the text searched), is about maximizing triangles in k-regular graphs. It cites neither 2610.36127, Saegusa, Ábrego et al. nor trace-minimality. Its reference list has 25 entries and none of these. But by complementation it contains exactly this refutation:
    - *The translation.* For graphs in R_d(N), τ(G) + τ(Ḡ) = C(N, 3) − Nd(N − 1 − d)/2 is constant (Goodman). Here C(144, 3) − 144·95·48/2 = 159024, and indeed 107136 + 51888 = 159024. So minimizing a₃ = 6τ in R₉₅(144) is the same as maximizing τ in R₄₈(144).
    - The complement of H = K₄₈,₄₈,₄₈ minus a perfect matching is three K₄₈ joined by a perfect matching. That is the paper's Construction 5.1, G_k with k = 48 (page 7).
    - The complement of E₄₉ ∧ S is K₄₉ ∪ S̄, with S̄ 48-regular on 95 = 2k − 1 vertices.
    - So "H precedes every E₄₉ ∧ S at a₃" is the statement τ₄₈(144) > τ₄₈(95) + C(49, 3). That is Theorem 1.3 (page 2), which holds for every even k ≥ 18.
    - Their Lemma 5.2 ("Let d ≥ 16 be even. Every d-regular graph G on 2d + 3 vertices satisfies τ(G) ≥ 3d/2 + 3"), at d = 46, gives τ(S) ≥ 72. That is exactly the threshold needed here (τ(S) > 71); the argument above gave 78.
    - Consequently Saegusa's Conjecture 23, as printed, fails for every n divisible by 3 with n ≥ 27 (k = n/3 − 1, from even k_theirs = 2n/3 ≥ 18). That is a wider range than this file's own n ≥ 54.
    - Caveat: the paper never mentions trace-minimal graphs, so the refutation of Conjecture 23 is implicit there. A note pointing this out would be new as a remark, not as mathematics.
  - *Other citing work.* Semantic Scholar lists no citations of 2610.36127. An arXiv abstract search for "trace-minimal" finds nothing after 2610.36127. A web search and a GitHub issue search for Saegusa or trace-minimal counterexamples found nothing; the GitHub search was rate-limited after a few queries.

- **c0061, arXiv:2610.41155v1 (Bhattacharya, Dai, Hou and Tong, posted October 30, 2026), §1.3. The conjecture is Stanley's, in a comment on MathOverflow question 190646 (Makhlin, December 2014).**
  - *Statement in the citing paper.* Read from rendered page 3: "In a MathOverflow post [Mak] I. Makhlin conjectured that P_λ(−t) is monomial positive when λ_i − λ_{i+1} ≥ 2 for all i < ℓ(λ). R. Stanley conjectures in a response in that same post that in fact under those conditions P_λ(−t) is Schur positive."
    - P_λ(t) here is the Hall–Littlewood symmetric function of Theorem 2.1, in Λ[t] with infinitely many variables. Alexandersson's symmetric functions catalogue words it the same way.
  - *The original.* The question body and all comments were read through the Stack Exchange API (question last edited December 17, 2014).
    - Makhlin's revised question: "Consider a sequence of nonnegative integers λ = (λ_1, …, λ_n) with λ_i ≥ λ_{i+1} + 2", with P_λ(x_1, …, x_n; t) = Σ_{σ∈S_n} σ(x^λ ∏_{i<j} (x_i − t x_j)/(x_i − x_j)). He adds: "all parts are distinct, so no normalization is needed. I'm just trying to accentuate the fact that I'm concerned with this specific polynomial, not an element of Λ_{ℂ[t]}."
    - So the polynomial has exactly n variables, where n is the length of the sequence. A zero can appear only as the last entry, after a part of at least 2.
    - Stanley's comment (December 21, 2014): "Some random checking suggests that an even stronger statement is true: under your condition on λ, the expansion of P_λ(x;−t) in terms of Schur functions has coefficients that are polynomials in t with nonnegative coefficients."
    - His later comment (December 23) again writes P_λ(x_1, …, x_n; t) with λ = (λ_1, …, λ_n).
    - Earlier in the thread Stanley gave P_{2,2}(x; −t) = m_{2,2} + (t + 1)m_{2,1,1} + (−t³ + 3t + 2)m_{1,1,1,1} against Makhlin's first, unrestricted version.
    - Makhlin replied (December 24): "the coefficient of each t^i in P_λ(x;−t) is the character of a certain finite-dimensional gl_n-rep". That again puts the statement in n variables.
    - The open-math-agents statement `statements/mo-190646.lean` formalizes Makhlin's question in this n-variable form.
  - *Witness.* λ = (3, 1) and the coefficient of s_{1111}.
  - *Recomputation.* Makhlin's symmetrization formula was evaluated as an antisymmetrization, divided by v_λ(t) where parts repeat, and expanded in Schur polynomials. This is a different method from the run's triangularity-and-orthogonality solve.
    - Control: it reproduces Stanley's P_{2,2}(x; −t) in four variables.
    - In four variables P_{(3,1)}(t) = s₃₁ − t s₂₂ − t s₂₁₁ + (t² + t³) s₁₁₁₁. So P_{(3,1)}(−t) has coefficient t² − t³ on s₁₁₁₁, and its monomial expansion has −t³ + t² + 5t + 3 on m₁₁₁₁.
    - This is the q = 0 case of the paper's own Example 6.3 (page 17).
  - *Why it does not refute Stanley.* s₁₁₁₁ needs at least four variables. In four variables the sequence is (3, 1, 0, 0), which breaks the gap condition.
    - In Makhlin's setting, n = 2, P_{(3,1)}(x_1, x_2; −t) = s₃₁ + t s₂₂, which is Schur positive.
    - The same λ also breaks the paraphrase of Makhlin's monomial conjecture, so the paraphrase is not what either author meant.
    - In Λ, Schur positivity fails even when λ_ℓ ≥ 2. Computed in |λ| variables:
      - (4, 2) has −t⁵ + t⁶ on s₁₁₁₁₁₁, and t³ − t⁴ on s₂₁₁₁₁;
      - (5, 2), (5, 3) and (6, 2) also have negative coefficients.
      - Only the one-row cases (2), …, (8) are positive.
    - Stanley's n-variable reading survived a small sweep: every sequence with gaps of at least 2 and λ_n ≥ 0, for n = 2, 3, 4, 5 with λ₁ ≤ 14, 13, 11, 10 (458 sequences), has a Schur-positive P_λ(x_1, …, x_n; −t). This is small-range evidence, not a verification.
  - *Verdict: HOLDS-WEAK.* The witness refutes only the citing paper's paraphrase, which drops Makhlin's fixed number of variables. It is not a counterexample to Stanley's conjecture or to Makhlin's question. As with #148 in the arXiv sweeps, the literal wording is refuted but the intended statement is not.
  - *Novelty.* Searched December 2, 2026:
    - The MathOverflow thread has no report of a failure under the gap condition.
    - lefttosolve.com/p/mo-190646 lists Makhlin's question as open, with nobody having solved it.
    - lefttosolve.com/p/arxiv-2610.41155 and the open-math-agents files `statements/arxiv-2610.41155.lean`, pull request #95648 and the open #149824 concern the paper's Conjecture 1.2, not Stanley's.
    - Only version 1 of 2610.41155 exists.

- **c0399, arXiv:2610.02548v1 (Chin and Pylyavskyy, posted October 1, 2026), Conjecture 1.2. Posed by Chin in arXiv:2510.18031 (version 1 October 20, 2025; version 2 December 18, 2025) as Conjecture 6.1. Added on December 2, 2026.**
  - *Statement in the original.* Read from rendered page 43 of 2510.18031v2. The colouring is introduced with a genericity qualifier: "For a generic initial labeling λ ∈ ℝⁿ, we can color this mutation either red or blue, depending on the evaluation of the max function. If the maximum is Σ_i Γ_ik t_i^λ(t), then we call this a Γ-mutation, and color it red. Otherwise if the maximum is Σ_j Δ_jk t_j^λ(t), then we call this a Δ-mutation, and color it blue."
    - Conjecture 6.1 follows: "The number of Γ-mutations in one period is the number of roots in the root systems associated to each Γ-component, totaling to h_Γ · r."
    - Version 1 has the same sentence on page 43.
    - The page also describes the space of labelings as "partitioned into chambers based on the sequence of colored mutations λ produces in one period", with walls between them.
    - So in the original, mutations are coloured only for generic λ, and the conjecture counts coloured mutations. A tie has no colour, and a labeling with a tie is outside the definition.
  - *Statement in the citing paper.* Read from rendered pages 3, 6, 9 and 24 of 2610.02548v1.
    - §1.3 (page 3) defines a mutation as red if the maximum "is attained by the term coming from the Γ-direction", and blue if attained by the Δ-direction. It lets f(s) be the number of red mutations in the next application of τ on S = ℝ^{|V(Q)|}. Conjecture 1.2 is stated without the word "generic" and is called equivalent to f being homomesic.
    - §2.2 (page 6) repeats Chin's "If … Otherwise if" definition without the qualifier.
    - §3 (page 9) supplies the convention: "Any point on a wall of 𝒵 represents a nongeneric initial tropical labeling (i.e. contains a mutation that is neither blue nor red), whereas a point inside a chamber of 𝒵 represents a generic tropical labeling."
    - Every proof counts chambers. The type A proof (Proposition 4.4, page 16) counts colours per chamber of 𝒵₂,ₙ via maximal laminations.
    - The computer verification of the exceptional types (§6, page 24) says explicitly: "(4) If the labeling is generic (every mutation is colored), verify the number of blue mutations".
    - Figure 2 (page 10) shows the coefficient-free A₂ fan (Example 3.2, page 11) with five chambers: RRRBB, RRBBR, RBBRR, BRRRB and BBRRR. That is 3 red per half period, so 6 = h_Γ·n per period.
  - *Ties.* Under the papers' own convention a tie is neither red nor blue (page 9), and the labeling is nongeneric. No definition in either paper counts a tie as red.
    - The bare "If … Otherwise if" sentence on page 6 could be read as making a tie red, since the maximum is then attained by the Γ-term. Under that reading the witness has 8 red mutations, still not 6. So no colouring rule makes the nongeneric labeling fit; the statement simply does not cover it.
  - *Witness.* Coefficient-free A₂ ⊗ A₁ with n = 2 and h_Γ = 3. The labeling is λ = (w, b) = (0, −1), which lies on a wall of the fan: the white initial value is 0, the Δ-sum is empty, and every Γ-sum is compared with 0.
  - *Recomputation.* A new script written from (2.2) and (2.3) of 2610.02548v1, using exact rational arithmetic, ran on the sandbox.
    - The witness gives the colour sequence B T R R T B T R R T over the 10 mutations of one period (2N = 10 time steps; the system returns to its start): 4 red, 2 blue and 4 ties. This matches the run's transcript.
    - At generic labelings, 3000 random rational labelings each were tested for A₂⊗A₁, A₃⊗A₁, A₄⊗A₁, A₂⊗A₂, A₃⊗A₂, A₂⊗A₃, A₃⊗A₃ and A₄⊗A₂. None had a tie, and every one gave exactly h_Γ·n red and h_Δ·n blue: (6, 4), (12, 6), (20, 8), (12, 12), (24, 18), (18, 24), (36, 36) and (40, 24).
    - Across the integer labelings in [−4, 4]², the 60 generic ones all give 6 red and 4 blue. The 20 on a coordinate wall give 4 ties, 4 red and 2 blue. λ = 0 gives 10 ties.
  - *Degenerate λ in the papers.*
    - The papers' proven cases deliberately avoid degenerate labelings. The proofs work chamber by chamber, and §6 discards any labeling that has an uncoloured mutation.
    - Chin's own Example 6.2 (page 43, A₂ ⊗ A₃, λ = (2, 0, −0.9, 1, −1, 4)) is shown with every mutation in Table 4 printed red or blue. I did not recheck that labeling for ties.
    - Above all, A₂ ⊗ A₁ is the A₂ case of Theorem 1.3 of 2610.02548v1, which is proved. Read over all labelings, that theorem would already be false at λ = (0, −1). The authors plainly mean generic labelings.
  - *Verdict: FAILS. This is not a counterexample.*
    - Chin's definition colours mutations only for generic labelings, and the witness is nongeneric: it sits on a wall of the Zamolodchikov fan.
    - At generic labelings the A₂ ⊗ A₁ count is 6 = h_Γ·n, as the citing paper proves and as recomputed here.
    - What the run found is that the citing paper's phrasing, which makes f a homomesy statistic on all of S = ℝ^{|V(Q)|}, leaves out the genericity qualifier. That observation is about wording. It also lies in a case the same paper proves, so it is not a result.
  - *Novelty.* Not applicable to a non-counterexample. For the record (December 2, 2026):
    - lefttosolve.com/p/arxiv-2610.02548 and /p/arxiv-2510.18031 return 404.
    - No open-math-agents pull request mentions either id.
    - 2610.02548 has only version 1.

- **c0522 (Lou and Yu, cited as Conjecture 1.1 of 2611.22690v1).** Checked by reading only; nothing needed recomputing.
  - *Claim.* k = 2 and G = three disjoint edges on six vertices: every 2-matching extends to the unique perfect matching, deleting any edge destroys that, and δ(G) = 1 ∉ {3, 4, 5}. The verifier itself wrote that this "is not a counterexample to a version requiring connectedness".
  - *Why it fails.* In Plummer's definition, which Lou and Yu use, a k-extendable graph is connected. The citing paper's Section 2 states the definition without the word "connected", but its own introduction (page 1) uses Plummer's theorem that every k-extendable graph is (k + 1)-connected, so δ(G) ≥ k + 1. That theorem is false for the witness. The run exploited an omitted word, not the conjecture.
  - *Verdict.* FAILS: not a counterexample.

- **c0413, arXiv:2610.20306v1 (L. Ta, posted October 14, 2026), Conjecture 1.2. Posed by Elhamdadi, Nunez and Singh, arXiv:2207.09257v1 (only version, July 19, 2022; J. Pure Appl. Algebra 227 (2023) 107400), Conjecture 6.2. Added on December 2, 2026.**
  - *Statement in the original.* Read from rendered page 15 of 2207.09257: "Conjecture 6.2. Any non-zero idempotent of the integral quandle ring of a quandle has augmentation value 1."
    - It comes right after: "The tables also show that all the idempotents of integral quandle rings have augmentation value 1. On the other hand, Proposition 3.1, preceding tables and Proposition 7.3 show that idempotents of a mod 2 and that of a complex quandle ring can have augmentation value 0 and 1 both."
    - The restriction is to coefficients in ℤ, and nothing else: there is no finiteness, connectedness or latin condition.
    - Page 2 defines the conjugation quandle Conj(G) by x ∗ y = yxy⁻¹. Page 3 notes that ε is a ring homomorphism, so every idempotent has augmentation 0 or 1.
  - *Statement in the citing paper.* Rendered page 1 of 2610.20306v1 has the same wording ("Let Q be a quandle. Then every nonzero idempotent element u ∈ ℤ[Q] has augmentation ε(u) = 1"). The paper is about this conjecture but does not refute it:
    - It proves the conjecture for medial quandles and a larger class (Theorems 6.3 and 6.7).
    - Page 2 says that Conjectures 1.1 and 1.2 "remain open in general", and that ENS formulated 1.2 "after verifying it for quandles of order up to 5 via direct computation".
    - Its Proposition 2.13 (page 5) builds augmentation-0 idempotents u = e − (1/n)Σ_x x for finite latin quandles of order n, but only over rings in which n is invertible. That is why the conjecture is stated over ℤ.
  - *Why no trivial example exists.* e_x − e_y is never idempotent. Its square is e_x − e_{x◁y} − e_{y◁x} + e_y, so it would need x◁y = y, which forces x = y because R_y is a bijection fixing y.
    - As a control, an exact solve over ℚ for Conj(S₃) on the sandbox finds only the three rational solutions of Proposition 2.13 type (coefficients −1/3, −1/3, 2/3 on the transpositions), and no integral one.
  - *Witness.* Conj(A₅), the 60 even permutations of {0, …, 4} in lexicographic order. The coefficient vector u has 27 nonzero integer entries, from −6 to 7, and sum 0.
  - *Recomputation.* A new script built Conj(A₅) under both conventions, x◁y = yxy⁻¹ and x◁y = y⁻¹xy, with permutations composed right to left. It checked the quandle axioms, including right distributivity on all 216000 triples, and computed u ∗ u − u over all 3600 pairs exactly.
    - Under the original convention yxy⁻¹ (ENS page 2), u ∗ u = u exactly.
    - Under y⁻¹xy, u itself is not idempotent, but the vector with each coefficient moved to the inverse permutation is. That is expected: inversion is an isomorphism between the two conjugation quandles. So the result does not depend on the convention.
    - u has augmentation 0 on each conjugacy class (sizes 20, 15, 12, 12, 1; its support is on the 3-cycles, the double transpositions and one class of 5-cycles).
  - *Verdict: HOLDS.* u is a nonzero integral idempotent of augmentation 0 in ℤ[Conj(A₅)], under the conjecture's own convention.
    - Caveats: the example comes from an automated search and is not structurally explained. Conj(A₅) is not connected, but the conjecture excludes no class of quandles. I did not look for a smaller example beyond the S₃ control.
  - *Novelty.* Searched December 2, 2026:
    - Only version 1 of 2207.09257 and of 2610.20306 exists.
    - lefttosolve.com/p/arxiv-2610.20306 and /p/arxiv-2207.09257 return 404, and no open-math-agents pull request mentions either id.
    - The trureturing issue #16112 ("Resolve ENS Conjecture 6.2") is an open preregistration with no result.
    - The related arXiv papers 2001.06843, 2204.11288, 2402.14661, 2601.07057, 2608.09149, 2609.03799 and 2609.09183 discuss trivial idempotents or the semi-latin idempotent conjecture. Jabłonowski's counterexamples to the latter have augmentation 1. No integral augmentation-0 idempotent was found in any of them.

- **c0599, arXiv:2610.36127v1 (Romero and Petingi), Conjecture 10, from Petingi and Rodríguez, Discrete Math. 244 (2002) 351–373. Added on December 2, 2026.**
  - *Statement as printed.* Read from rendered page 5: "Conjecture 10 (Petingi and Rodríguez [12]). Let G₀ be in R_d(n). If G₀ is ν-min in R_d(n) then, for each positive integer p, the graph G₀(p) is ν-min in R(G₀(p)). Conversely, if some graph G′ is ν-min in R(G₀(p)) then there exists G′₀ in R_d(n) such that G′ = G′₀(p)."
    - The definitions are on pages 2 and 5. G₀(p) = G₀ ∪ pK_{d+1}. R(G) is the class of regular graphs with the same numbers of vertices and edges as G, here R_d(n + p(d + 1)). ν is the number of induced 3-paths.
    - "ν-min" is defined on the almost-regular class A_{n,m}, which equals R_d(n) when m = nd/2.
    - Remark 11: Σ C(d_i, 2) = 3τ + ν, so ν-min is the same as τ-max.
    - The paper proves the conjecture for n ≥ d³ (Proposition 26, page 8), and its abstract cites Gong et al. for d ≤ 5. The witness, with d = 28 and n = 55, is outside both.
  - *The original.* ScienceDirect refused the request (HTTP 403, also through Semantic Scholar's open-access link, PII S0012365X01000954), so the wording above was not checked against the 2002 paper.
    - Chen, Gong, Lu, Tu and Yuan (below) state it independently: ν_k(n + m(k + 1)) = ν_k(n) and, "more strongly, … every extremal graph on n + m(k+1) vertices is the disjoint union of an extremal graph on n vertices and m copies of K_{k+1}". That is consistent with Conjecture 10.
  - *Witness.* d = 28, n = 55, p = 1. H is three copies of K₂₈ joined by a perfect matching between halves, which is 28-regular on 84 vertices.
  - *Recomputation.* An exact brute force over all C(84, 3) triples, on the sandbox, gives counts (20776, 62412, 2268, 9828) for 0, 1, 2 and 3 induced edges. So ν(H) = 2268 and τ(H) = 9828, which agrees with the trace formula.
    - For F in R₂₈(55) with complement X, Goodman's identity gives τ(F) + τ(X) = C(55, 3) − 55·28·26/2 = 6215.
    - Since K₂₉ has no induced 3-path, ν(F ∪ K₂₉) = ν(F) = 55·C(28, 2) − 3τ(F) = 2145 + 3τ(X). The identity was checked against a brute-force count on a circulant F.
    - So every padding is beaten by H exactly when τ(X) ≥ 42 for every 26-regular X on 55 vertices.
  - *The bound τ(X) ≥ 42, step by step.* I found no gap.
    - (i) For a triangle T, the 52 outside vertices have 3·24 = 72 neighbours in T. Since C(k, 2) ≥ k − 1, at least 1 + 72 − 52 = 21 triangles meet T in at least two vertices.
    - (ii) For two vertex-disjoint triangles those families are disjoint, giving τ ≥ 42. So if τ ≤ 41, any three vertices of a triangle meet every triangle, and deleting them (or any three vertices, if X has no triangle) leaves Y triangle-free on 52 vertices with minimum degree at least 23.
    - (iii) 23 > 2·52/5, so Y is bipartite. Here 23·5 > 2·52 contradicts a shortest odd cycle of length at least 5.
    - (iv) Each part of Y has between 23 and 29 vertices, so each vertex of Y misses at most 6 vertices of the other part.
    - (v) A deleted vertex has at least 24 neighbours in Y. If its smaller side count s is at least 3, it lies in at least s·(max(s, 24 − s) − 6) ≥ 45 triangles (the minimum over s = 3, …, 13 is 45, at s = 3). So s ≤ 2.
    - (vi) Putting each deleted vertex on its smaller side gives a cut with at most 3·2 + 3 = 9 internal edges.
    - (vii) But in a 26-regular graph e(A) − e(B) = 13(|A| − |B|), and |A| ≠ |B| because 55 is odd. So some cut side has at least 13 internal edges, a contradiction.
    - Hence ν(F ∪ K₂₉) ≥ 2271 > 2268 for every F. Both directions of Conjecture 10 then fail at (28, 55, 1): R₂₈(55) is nonempty (circulant), so a ν-min G₀ exists, but G₀(1) is not ν-min, and no ν-min graph of R₂₈(84) is a padding.
    - An annealing search over X, run for context only, reached τ(X) = 164. It is not tight: 2610.39461's Theorem 1.2 construction reaches 143. It has no bearing on the proof.
  - *Verdict: KNOWN.* Chen, Gong, Lu, Tu and Yuan, "The maximum number of triangles in regular graphs", arXiv:2610.39461v1 (October 29, 2026), rendered pages 1–3 and 7:
    - Construction 5.1 is exactly this H: "three disjoint copies of K_k … add a perfect matching between V_ij and V_ji", with τ(G_k) = 3C(k, 3).
    - Lemma 5.2 ("Let d ≥ 16 be even. Every d-regular graph G on 2d + 3 vertices satisfies τ(G) ≥ 3d/2 + 3"), applied with d = 26, is the bound τ(X) ≥ 42.
    - Theorem 1.3 gives τ_k(3k) > τ_k(2k − 1) + C(k + 1, 3) for every even k ≥ 18.
    - Corollary 1.6 says the Petingi–Rodríguez conjecture "fails in general" for every even k ≥ 18, holds when k or r is odd or 3r ≤ 2(k + 1), and holds for n ≥ Ck.
    - The run's witness is their k = 28 instance.
    - Their paper appeared three days after 2610.36127v1, which still lists the conjecture as open.
  - *Novelty.* lefttosolve.com and open-math-agents have nothing on 2610.36127, Conjecture 10 or 2610.39461. The web search found 2610.39461.

- **c0061-r2, Stanley's conjecture on MathOverflow 190646, corrected statement (`targets/c0061/statement-corrected.md`). Added on December 2, 2026.**
  - *Statement, re-read through the Stack Exchange API on December 2, 2026.* The thread has 2 answers and 12 comments, last activity February 14, 2019, and the question was last edited December 17, 2014.
    - Makhlin's question: "Consider a sequence of nonnegative integers λ = (λ_1, …, λ_n) with λ_i ≥ λ_{i+1} + 2 (the weight λ − 2ρ is dominant …)". The polynomial is P_λ(x_1, …, x_n; t) = Σ_{σ∈S_n} σ(x^λ ∏_{i<j}(x_i − t x_j)/(x_i − x_j)), "all parts are distinct, so no normalization is needed".
    - Stanley's comment (December 21, 2014): "under your condition on λ, the expansion of P_λ(x;−t) in terms of Schur functions has coefficients that are polynomials in t with nonnegative coefficients."
    - So the claim is coefficientwise in t, in exactly n variables. Entries are nonnegative integers, so λ_n = 0 is allowed as long as λ_{n−1} ≥ 2.
    - Stanley's proof (December 23) covers gaps of at least n − 1. Makhlin (December 24) added that "the coefficient of each t^i in P_λ(x;−t) is the character of a certain finite-dimensional gl_n-rep (as the mentioned argument shows)". Earlier (December 14) he had said his argument concerns only "large enough" weights.
  - *Witness.* n = 6, λ = (10, 8, 6, 4, 2, 0). Every gap is 2 and λ₆ = 0 is a nonnegative entry, so it satisfies the condition. It is the smallest admissible λ with six entries.
    - The claimed term is the coefficient of s_(6,6,6,4,4,4), a partition with six parts, so s_μ is nonzero in six variables. The claimed coefficient is t⁸ + 2t⁹ + 3t¹⁰ − t¹¹.
  - *Recomputation (search runner, exact arithmetic).*
    - Route 1 is my own antisymmetrization code from the round-1 check (the Schur coefficient is read off at x^(μ+δ) in Alt(x^λ ∏_{i<j}(x_i + t x_j))). It gives 247 Schur terms. Exactly one has a negative t-coefficient: s_(6,6,6,4,4,4), with coefficient (0,0,0,0,0,0,0,0,1,2,3,−1), i.e. t⁸ + 2t⁹ + 3t¹⁰ − t¹¹. The s_λ coefficient is 1.
    - Route 2 does not use antisymmetrization. It evaluates the defining sum over all 720 permutations of the rational function directly, at three random exact rational points (x, t). It compares that with Σ c_μ(t) s_μ(x), where each s_μ is evaluated as a ratio of determinants.
      - All three points agree exactly.
      - As a planted-defect control, changing the −1 at t¹¹ to +1 breaks agreement at every point.
  - *Readings.*
    - The negative coefficient is in t itself, so the coefficientwise claim fails.
    - Even the weaker reading "nonnegative for every t ≥ 0" fails, since 1 + 2t + 3t² − t³ < 0 for t > 3.63. It holds only for t in about [0, 3.6], which includes [0, 1].
    - Makhlin's weaker monomial question is not refuted here. All 1206 monomial coefficients (partitions of 30 with at most six parts, via Kostka numbers) are polynomials in t with nonnegative coefficients.
    - Makhlin's remark that each t-coefficient is a gl₆ character cannot hold for this λ, since a character is Schur-positive.
    - The round-1 sweep (n ≤ 5, 458 sequences) had no failure, so six variables is the first place it can fail, and it does so at the smallest λ.
  - *Verdict: HOLDS.* This is a genuine counterexample to Stanley's Schur-positivity conjecture in its intended n-variable form, on Makhlin's own gap condition. It is not a counterexample to Makhlin's monomial-positivity question.
  - *Novelty (December 2, 2026).*
    - The MathOverflow thread has no answer or comment after February 2019 reporting a failure. Its linked question 341492 (2019) asks about the transition matrix, not positivity.
    - lefttosolve.com/p/mo-190646 lists the problem as open. Its statement `statements/mo-190646.lean` (open-math-agents pull request #122846, merged November 29, 2026) formalizes Makhlin's monomial version, which this λ does not refute, and no pull request closes it.
    - No issue or pull request in trureturing, 1337isnot1337/solved-conjectures, mxym/math, Javiops/conjeturas-resultados, s66lem/conjectures or kolinhuang0427/open-math-results mentions Makhlin or 190646 in this sense.
    - Feigin–Makhlin (arXiv:1505.04269) makes no positivity claim for P_λ(−t). 2610.41155 (§1.3) and the symmetric functions catalogue list the conjecture as open.
    - A GitHub code search for "190646" found nothing relevant.
    - Not searched: papers citing the MathOverflow post (no citation index covers it), and OpenAlex (daily budget exhausted).

- **c0399-r2 and c0399-p1, Chin's conjecture on the corrected statement (`targets/c0399/statement-corrected.md`, generic labelings only). Added on December 2, 2026.**
  - *Witnesses.*
    - r2: six vertices (black b, p, q; white w, u, v). Γ edges w–b, u–p, v–q; Δ edges p–v, q–u. Start at (b, w; p, q, u, v) = (1, 3; 1, 2, 3, 5).
      - This is the disjoint union of A₂ ⊗ A₁ (the edge b–w, with Δ two isolated vertices) and A₂ ⊗ A₂ (the square).
      - Γ = 3A₂, so h_Γ = 3 and n = 6.
    - p1: five vertices (black b, c; white w, u, v). Γ has no edges; Δ edges b–w, c–u, c–v. Start at (2, 1, 1, 1, 2).
      - This is A₁ ⊗ A₂ ⊔ A₁ ⊗ A₃, so Γ = 5A₁, h_Γ = 2 and n = 5.
  - *Recomputation (sandbox, exact integers).* τ is applied as "all black, then all white", using x_k ← max(Γ-sum, Δ-sum) − x_k. A mutation is red if the Γ-sum is larger, blue if the Δ-sum is larger, and a tie otherwise.
    - r2: the least joint period is 30 sweeps, with 96 red, 84 blue and no ties. The edge component alone has least period 5 with 6 red and 4 blue. The square alone has least period 6 with 12 red and 12 blue.
    - p1: the least joint period is 30 sweeps, with 54 red, 96 blue and no ties. A₁ ⊗ A₂ alone has period 5 with 4 red. A₁ ⊗ A₃ alone has period 6 with 6 red.
    - Both labelings are generic, so neither depends on ties, and the run's counts are correct.
  - *Each component satisfies the conjecture exactly.*
    - r2: 6 = 3·2 on the edge and 12 = 3·4 on the square.
    - p1: 4 = 2·2 and 6 = 2·3.
    - The excess (96 against 18, and 54 against 10) arises only because the components have different periods: 5 = h(A₂) + h(A₁) and 6 = h(A₂) + h(A₂) in r2, and 5 = 2 + 3 and 6 = 2 + 4 in p1. "One period" of the union is then the least common multiple, 30, and the count over 30 sweeps is a sum of whole component periods.
  - *The framework.*
    - Chin's Theorem 1.1 (2510.18031, rendered page 2) bounds the period by "h_Γ + h_Δ, where h_Γ, h_Δ are the Coxeter numbers of Γ, Δ".
    - Corollary 3.15 (page 17) proves the common Coxeter number only "in a connected admissible Dynkin biagram": "all irreducible components of Γ (resp. Δ) have the same Coxeter number h_Γ (resp. h_Δ)".
    - Chin's Conjecture 6.1 (page 43) colours mutations "for one period h_Γ + h_Δ". The citing paper fixes "one period" the same way (2610.02548, page 11: "The Coxeter number for A₂ is h = 3, so the length of one period is 5").
    - In both witnesses the Δ-components have different Coxeter numbers (A₁ and A₂ in r2; A₂ and A₃ in p1). So h_Δ, and with it "one period", is not defined for them.
    - The citing paper also states Conjecture 1.2 as "equivalent to the statement that f is homomesic under τ" (page 3). Homomesy holds for both unions: the average number of red mutations per sweep is 6/5 + 12/6 = 3.2 = 96/30 for r2, and 4/5 + 6/6 = 1.8 = 54/30 for p1.
  - *Verdict: HOLDS-WEAK (literal wording only).* The labelings are generic, so this is not the tie issue of round 1. But the witnesses refute only the reading "count over the least joint period" for a disconnected quiver whose components have incompatible periods.
    - That reading lies outside Chin's framework, where h_Δ is defined for connected biagrams.
    - It disagrees with the citing paper's own equivalent homomesy form.
    - Every connected piece satisfies h_Γ·n exactly.
    - This is not a counterexample to the conjecture as intended. At most, the statement in 2610.02548 should say "connected".
  - *Novelty.* GitHub issue and code searches for 2610.02548, "Chin red mutations" and "homomesy tropical T-system" found only arXiv feed mirrors, and Zenodo has nothing. Nothing addresses disconnected unions.

- **c0061-p1, Stanley's n-variable conjecture, a second witness. Added on December 2, 2026.**
  - *Witness.* n = 12, λ = (22, 20, …, 2, 0), with all gaps 2 and last entry 0, and μ = (13, 11, …, 11, 9), which has 12 parts and |μ| = 132 = |λ|.
  - *Recomputation (search runner).* A different route from the run's DFS: the Schur coefficient was written as a signed sum, over permutations σ with σ(μ + δ) − λ a possible score vector, of tournament polynomials Σ t^(number of pairs i < j won by j). Those were counted by a memoized recursion over vertices.
    - The routine was first validated on n = 6, where it reproduces t⁸ + 2t⁹ + 3t¹⁰ − t¹¹ from c0061-r2.
    - For n = 12 the full coefficient of s_μ is 6t⁵⁰ + 12t⁵¹ − 2t⁵² + 6t⁵³ + 6t⁵⁴ + 5t⁵⁵ + 4t⁵⁶ + 4t⁵⁷ + 4t⁵⁸ + 3t⁵⁹ + 2t⁶⁰ + 2t⁶¹ + 2t⁶² + t⁶³. Its only negative coefficient is −2 at t⁵², as claimed.
  - *Verdict: HOLDS.* It is a second, independent member of the family refuting Stanley's conjecture. Here the negative coefficient sits in the middle of the polynomial, not at its top. c0061-r2 remains the main result.

- **c0168-r1, Cazenave, arXiv:2611.03879v1 (posted November 2, 2026), §7, Conjecture 2 (corpus entry #20829). Added on December 2, 2026.**
  - *Statement as printed.* Read from rendered page 10: "Conjecture 2 (#20829). λ₂ ≤ µ₁ − 2. It is asymptotically tight on paths (λ₂ → 2, µ₁ → 4)."
    - Setting (page 1): "All graphs are simple, undirected and connected, with n ≥ 2 vertices". λ₂ is the second adjacency eigenvalue and µ₁ the largest Laplacian eigenvalue.
    - The section heading is "The most interesting unrefuted conjectures". Page 10 says they were tested "on all connected graphs with at most 9 vertices", on structured families up to n = 2000 (including "dumbbells"), and on closed-form families. Conjectures 1 and 7, not 2, were also run on all graphs with 10 vertices.
    - The conjecture is machine-generated: one of 305,755 corpus entries of Duhamel and Cazenave. The statement in `targets/c0168/statement.md` is faithful.
  - *Witness.* Two copies of K₁₆, each with edge {1, 2} deleted, plus a vertex z adjacent to vertex 1 of each copy (n = 33).
  - *Recomputation (sandbox, exact rationals).*
    - With U the two copy indicators, UᵀU = 16I and UᵀAU = 238I. By Courant–Fischer, λ₂ ≥ 119/8.
    - An exact LDLᵀ factorization shows (67/4)I − L is positive definite, so µ₁ < 67/4. As a control, (66/4)I − L is not positive definite.
    - Hence λ₂ − (µ₁ − 2) > 119/8 − 59/4 = 1/8. Floating point gives λ₂ ≈ 14.8815 and µ₁ ≈ 16.6373, a gap of about 0.244.
    - The same hub-with-deleted-edges construction violates the conjecture for every clique size k = 6, 8, …, 20, already at n = 13. Two cliques joined by a single edge (the dumbbells the paper tested) do not.
  - *Verdict: KNOWN.* The witness is correct and the statement is faithful, but the conjecture was refuted in public before our run, by three independent records:
    - **Henry Van Ness**, "An eleven-vertex counterexample to Cazenave's adjacency–Laplacian conjecture", dated 28 November 2026, at github.com/henryvn27/cazenave-20829 (created November 29, 2026 UTC), with Lean. His graph is two copies of K₄ minus an edge (two "diamonds") joined by a four-edge path, with a certified violation greater than 13/888 (rendered page 1).
    - **Jiayuan Wang and Qirui Zhu**, "A Minimal Counterexample to Cazenave's Spectral Graph Conjecture and the Sharp Universal Bound", hexagon:2611.01139v1 (hexagonmath.org), dated November 27, 2026 (rendered page 1). It gives an explicit 11-vertex counterexample, proves it is the unique smallest up to isomorphism, gives an infinite family with counterexamples of every order ≥ 11, and proves "the infimum of µ₁ − λ₂ over the stated class of graphs is exactly one, and it is not attained".
    - **andyst-dev/conjecture-hunting**, `cases/cazenave-spectral` (December 1–2, 2026), reproduces Wang–Zhu and screens all connected graphs on 11 vertices.
    - Our gap of about 0.244 is consistent with Wang–Zhu's bound: µ₁ − λ₂ is always greater than 1, so λ₂ − (µ₁ − 2) < 1.
  - *Other records.* the-omega-institute/trureturing #26790 ("Preregister screen: Cazenave Conjecture 2 #20829", November 5, 2026) ended unresolved. Zenodo and DataCite searches for 2611.03879 returned nothing.

- **c0467-r1, Stapledon, "Equivariant Ehrhart theory", arXiv:1003.5875v3, Conjecture 12.2 (cited in Clarke, arXiv:2610.17988v1, Remark 8.9; run on `targets/c0467/statement-corrected.md`). Added on December 2, 2026.**
  - *Original.* Read from rendered page 37: "Conjecture 12.2. If φ[t] is effective, then φ[1] is a permutation representation."
    - Page 36 adds: "When φ[t] is effective, the ungraded character φ[1] = Σ_i φ_i has non-negative integer values (Proposition 6.4), and if G is cyclic of prime order, then this guarantees that φ[1] is a permutation representation."
    - The standing setting is any finite group acting linearly on M′ = M ⊕ ℤ, with equivariant height and a G-invariant lattice polytope. That is quoted in the corrected statement, which is faithful.
    - Clarke (rendered page 39, Remark 8.9) treats the conjecture as open and notes it holds for cyclic groups of prime order.
  - *Witness.* G = S₃ × C₅ and P = join(Q, R), 14-dimensional.
    - Q is the pyramid over the hull of ±-shifted unit vectors, with S₃ permuting coordinates and C₅ trivial.
    - R = conv(2f₁, …, 2f₁₀) in the lattice where both five-coordinate blocks have even sum. C₅ rotates the blocks, and odd elements of S₃ swap them.
  - *Recomputation (sandbox, exact).*
    - The cone over the join is the product of the two cones, with heights adding, so φ_P = φ_Q·φ_R. Each factor was recomputed from scratch.
    - **φ_Q.** The facets of Q were found and checked exactly. Fixed lattice points in kQ were counted for k ≤ 12: identity 1, 9, 43, 139, 351, …; transposition 1, 5, 19, 47, 97, …; 3-cycle 1, 3, 7, 13, 21, …. Multiplying by det(I − tρ) gives 1 + 4t + 8t² + 4t³ + t⁴, 1 + 2t + 6t² + 2t³ + t⁴ and 1 + t + 2t² + t³ + t⁴, with every coefficient from t⁵ to t¹² zero.
    - **φ_R.** Fixed points were counted by a dynamic program over the cycles of each group element, up to height 24. The results are 1 + 20t + 110t² + 100t³ + 25t⁴ at the identity and the 3-cycle, 1 + 10t² + 5t⁴ at a transposition, and 1 at every (g, z^j) with j ≠ 0. Coefficients 10 to 23 are zero.
    - **Effective.** The multiplicities of all 15 irreducible characters of S₃ × C₅ are nonnegative in every degree from 0 to 8. They match the run's table, e.g. (16, 14, 4) in degree 2 for each nontrivial C₅ character.
    - **Not a permutation character.** φ[1] takes the values 4608, 192 and 1536 at (g, 1), and 18, 12 and 6 at (g, z^j) for j ≠ 0.
      - If φ[1] were the character of a G-set X, then, because ord(g) is prime to 5, ⟨(g, z)⟩ = ⟨g⟩ × ⟨z⟩.
      - So g ↦ φ[1](g, z) = |(X^z)^g| would be a permutation character of S₃.
      - But its sign multiplicity is (18 − 3·12 + 2·6)/6 = −1. Hence φ[1] is not a permutation representation.
  - *Verdict: HOLDS.* The witness satisfies Stapledon's hypotheses, and the conclusion fails. As Stapledon's own remark predicts, a counterexample needs a group that is not cyclic of prime order.
    - The automatic audit also rates it clean. It notes that P lacks the integer decomposition property, which the conjecture does not assume.
  - *Novelty (December 2, 2026).* Nothing found that refutes Conjecture 12.2.
    - Elia–Kim–Supina (arXiv:2205.05900), Santos–Stapledon (arXiv:2311.17273), Ardila–Schindler–Vindas-Meléndez (arXiv:1911.11159, which lists 12.2 as Conjecture 5.6), Clarke–Kölbl (arXiv:2412.06524, which lists it as open), and Clarke's Parts I and II (arXiv:2209.00755, 2610.17988) refute or discuss Conjectures 12.1, 12.3 and 12.4, but not 12.2.
    - GitHub issue and code searches: trureturing #26306 and #26354 are Clarke's Conjectures 8.5 and 8.7; Linked-Liszt/formal-math-exploration `results/clarke-questions` covers Clarke's questions only.
    - Nothing in the trees of mxym/math, Javiops, 1337isnot1337, s66lem, kolinhuang0427 or PrincipiaMathOrg. lefttosolve returns 404. Zenodo, DataCite and the web had nothing.

- **c0084-r2, Boe–Graham strengthened parabolic Lookup Conjecture [BG03, Conj. 1.2], as paraphrased by Gaetz–Gao, arXiv:2611.33572v1, §1.2. Added on December 2, 2026.**
  - *Statements.*
    - BG03 (Amer. J. Math. 125 (2003), 317–356) could not be read: it is not on arXiv, and Project MUSE, Boe's home page and CiteSeerX gave no text.
    - Gaetz–Gao, rendered page 2, after defining W^J as "minimal-length representatives of right W_J-cosets" and using edges "x → y if txW_J = yW_J": "When W_J is finite, write M_J for the set of maximal representatives of right W_J-cosets. For x ≤ w in M_J, their assertion asks whether positive defect somewhere in [x,w] forces positive defect at x or at an upward reflection neighbor that also belongs to M_J."
    - Their Corollary 1.3 proves the full (non-parabolic) Lookup Conjecture in every finite Weyl group.
    - Carrell–Kuttler (arXiv:math/0404393, rendered page 5) state Boe–Graham's parabolic form for Schubert varieties X ⊂ G/P as: rationally smooth at x "if and only if |E(X,y)| = dim X for all y on an edge of Γ(X) containing x", where Γ(X) is the T-curve graph in G/P.
  - *Recomputation (sandbox, my own exact W(F₄)).*
    - |W| = 1152, ℓ(w) = 22, |[e,w]| = 1064, ℓ(x) = 12, x and w in M_J (right descents contain J = {b,c}), |W_J| = 8 and q_w(x) = 0.
    - [x,w] has 200 elements, 16 with positive defect, 8 of them in M_J.
    - x has 10 upward neighbours tx ≤ w. The 4 that lie in M_J all have defect 0, so the run's claim is correct under the literal paraphrase.
    - But the neighbour u = s_(e₂+e₄)x (length 13, q = 1) is not in M_J, and its coset uW_J has maximal representative z = ub (length 14, q = 1). The same holds for the reflection with normal (½, −½, ½, −½).
    - In the G/P Bruhat graph the coset xW_J is joined to these cosets. The G/P defect of a coset equals q_w at its maximal representative: the degree drops by the 4 reflections of W_J, and so does the dimension.
    - So under the coset (G/P) reading, x has an upward neighbour of positive defect, the hypothesis fails, and the example is not a counterexample. Under the full non-parabolic reading the hypothesis fails too, as Gaetz–Gao's theorem requires.
  - *Verdict: HOLDS-WEAK.* The witness refutes only the reading in which the neighbour tx must itself lie in M_J. It does not refute the natural parabolic form, where neighbours are cosets txW_J (T-curves in G/P), represented by their maximal elements.
    - Which reading BG03's Conjecture 1.2 uses cannot be settled without BG03.
    - Boe and Graham report verifying their conjectures in finite Weyl groups of small rank (as cited by Gaetz–Gao). An F₄ counterexample to their actual Conjecture 1.2 would conflict with that, which favours the coset reading.
    - Treat this as unconfirmed until BG03's wording is read.
  - *Novelty.* GitHub issue and code searches for 2611.33572, "lookup conjecture" and Boe–Graham found only feed mirrors and kolinhuang0427's notes for a different Gaetz paper. lefttosolve returns 404, and Zenodo, DataCite and the web had nothing.

- **c0202-p1, Degni–Drisko, "Gray-ordered binary necklaces", Electron. J. Combin. 14 (2007) #R7, Conjecture 3.12 (cited in arXiv:2610.24758v1). Added on December 2, 2026.**
  - *Original.* Read from rendered pages 7 and 11. Page 7: "Note that the only places where more than one bit flip is required to get from α to the next necklace occur when α = β^k for some odd necklace β and some k > 1. We have verified that this observation holds for all n ≤ 37".
    - Page 11: "Conjecture 3.12. Let α ∈ V^n be a Gray necklace which is not a power of an odd prime Gray necklace, and let β ∈ V^n be the least Gray necklace greater than α in the Gray order. Then ham(α, β) = 1."
    - "Odd" is parity of weight (page 3: "We say that α is even (respectively, odd) if par(α) = 0 (respectively, par(α) = 1)"). A prime Gray necklace is one strictly less than all its conjugates (page 7).
    - The conjecture is for every n.
    - The citing paper (rendered page 2) paraphrases it as "except immediately after powers of odd primes (in their sense)".
  - *The run's reading.* The run tested an "odd-prime-exponent" reading, exempting only predecessors whose repetition exponent is an odd prime. That is not what Degni and Drisko wrote. The exemption concerns powers of odd-weight prime necklaces.
  - *Recomputation (sandbox).* In the citing paper's convention (BRGC rank, smallest-rank rotation as first occurrence), with n = 38:
    - x = (0¹⁸1)² and y = (0¹⁷11)² have minimum rotation ranks 1048574 and 1048578.
    - The three words of intervening rank all have earlier rotations, so x and y are consecutive.
    - The minimum Hamming distance between their necklaces is 2. The run's arithmetic is correct.
    - But x = w² with w = 0¹⁸1 of weight 1 (odd), primitive, and its own first occurrence: a prime necklace of odd weight. So x is a power of an odd prime Gray necklace, and the step after it is exactly the case Conjecture 3.12 exempts.
    - The verifier and the automatic audit say the same: "degenerate: True … precisely the word-power exception".
    - The length 38 is also composite, so the citing paper's Conjecture 1 (prime n) is not touched either.
  - *Verdict: FAILS.* This is not a counterexample. The witness needs a reading Degni and Drisko did not intend.
  - *Related record.* sparklesviii23/solved-conjectures issue #15 ("Degni–Drisko Conjecture 3.12", closed December 2, 2026) reports Conjecture 3.12 "Proved for all lengths (written)", with manuscript, Lean and audit links. It is unrefereed and was not checked here.

- **c0120-r1, Z. Chen, "Log-concavity and unimodality of cluster monomials of type A₃", arXiv:2601.21496 (v1 January 29, 2026; v4 May 13, 2026), Conjecture 5.11(1). Cited as Conjecture 1.1(1) of Chen, arXiv:2610.09312v3. Added on December 2, 2026.**
  - *Original.* Read from rendered pages 7, 9 and 22 of 2601.21496. Page 22: "Conjecture 5.11. We conjecture that the following two statements hold. (1) The cluster monomials of type A_n with n ⩾ 4 are log-concave and unimodal. (2) The strongly isomorphism of cluster algebras keeps the log-concavity and unimodality of cluster monomials of type A_n with n ⩾ 4. Namely, the log-concavity and the unimodality of cluster monomials are independent of the choice of the initial seed."
    - Log-concavity (Definition 3.1, page 7) is coordinatewise: a²_{…,i_j,…} ⩾ a_{…,i_j−1,…}·a_{…,i_j+1,…} for every j, with zeros outside the box.
    - Definition 3.5 (page 9): "a cluster monomial is called log-concave (unimodal) if it is log-concave (unimodal) as a Laurent polynomial with respect to the initial cluster x". The initial seed is any vertex t₀ of the cluster pattern (page 5).
    - So the conjecture covers all cluster monomials, not just cluster variables, and coordinatewise coefficients of the Laurent expansion, not the F-polynomial.
    - Its intended scope is every initial seed. The citing paper, by the same author, says so (rendered page 23): "A positive answer to Question 8.2, together with Theorem 1.3, would prove part (1) of Conjecture 1.1 for every initial seed." Its Theorem 1.3 proves the fan case.
    - The extracted statement and conventions in `targets/c0120/statement.md` are faithful. Unimodality is a separate clause, so refuting log-concavity suffices.
  - *Witness.* A decagon with boundary edges 1 (type A₇). The initial triangulation (a, b, c, d, e, f, z) = (p₀₄, p₁₃, p₁₄, p₆₈, p₀₆, p₀₈, p₀₅) is not a fan: 06, 68 and 08 bound an internal triangle. M = p₂₉·p₃₇¹⁴, where the diagonals 29 and 37 do not cross.
  - *Recomputation (search runner, exact integers, my own code).*
    - All 35 diagonals were obtained from the initial triangulation by Ptolemy flips (breadth-first over triangulations). Each was checked by multiplying back. p₂₉ has 14 Laurent terms and p₃₇ has 12, all positive.
    - p₃₇¹⁴ has 87,788 terms, and M has 342,804.
    - The slice [a⁻⁶b⁷c⁻⁸d⁻¹⁴e¹³f⁰]M is 189189z⁻⁹ + 93522z⁻⁸ + 48048z⁻⁷. At z⁻⁸, 93522² − 189189·48048 = −343,788,588 < 0, as claimed.
    - Over all exponents and directions, M has 127 log-concavity violations.
  - *Verdict: HOLDS.* This refutes Conjecture 5.11(1) (Conjecture 1.1(1)) in its intended all-seeds scope.
    - Theorem 1.3 of 2610.09312v3 says every cluster monomial is log-concave in fan coordinates. So this M is log-concave in a fan seed but not in this one, which also answers the citing paper's Question 8.2 and Conjecture 5.11(2) (seed independence) in the negative.
    - Unimodality is not addressed: the exhibited slice is unimodal.
    - The automatic audit is clean.
  - *Novelty (December 2, 2026).*
    - the-omega-institute/trureturing #34246 ("Preregister: Chen Question 8.2 on seed independence in type A", November 25, 2026, still open) probed types A₄, A₅ and A₆ up to total monomial degree four and found "no seed disagreement". The question is left unresolved there. Our witness is in A₇ with degree 15.
    - No other record: searches of trureturing, open-math-agents, 1337isnot1337, sparklesviii23, kolinhuang0427, s66lem, Javiops and mxym/math issues and code turned up nothing, and lefttosolve returns 404 for both papers. Zenodo and DataCite list only the two papers.
    - The ids appear on GitHub only in arXiv feed mirrors.

- **c0084-r4, the second Boe–Graham witness. Added on December 2, 2026.**
  - It is the same F₄ example as c0084-r2: the same w = (−I)AD, and x(v) = (−c, −d, a, b), i.e. x(e_i) = (e₃, e₄, −e₁, −e₂). Its certificate lists the same four neighbours in M_J (normals e₄, e₃ − e₄, e₃, e₃ + e₄, all of degree 22).
  - So the same objection applies: the neighbour s_(e₂+e₄)x lies outside M_J, but its coset's maximal element z has q_w(z) = 1.
  - *Verdict: HOLDS-WEAK,* for the same reason as r2.
  - *Correction written.* BG03 is still unreadable, so `targets/c0084/statement-corrected.md` quotes the two readable restatements:
    - Carrell–Kuttler, arXiv:math/0404393, page 5, giving the G/P form ("a Schubert variety X in G/P is rationally smooth at x if and only if |E(X,y)| = dim X for all y on an edge of Γ(X) containing x");
    - the citing paper's own definition of the parabolic Bruhat graph (edges x → y "if txW_J = yW_J").
  - It states the coset form, which needs zero defect at the maximal element of every neighbouring coset txW_J. It records that Carrell–Kuttler is a paraphrase, not BG03's wording.

- **c0121-r2, Z. Chen, "Log-concavity and unimodality of cluster monomials in fan coordinates of type A_n", arXiv:2610.09312v3, Conjecture 1.1(2) and Question 8.2 (seed independence). It also bears on Chen, arXiv:2601.21496v4, Conjecture 5.11(1)–(2). Added on December 3, 2026.**
  - *Statements, read on the rendered pages.*
    - 2610.09312v3, page 3: "Conjecture 1.1 ([CHS26, Conjecture 5.5], [Che26, Conjecture 5.11]). Let n ≥ 4. (1) Cluster monomials of type A_n are log-concave and unimodal. (2) For each cluster monomial of type A_n, these properties are independent of the choice of the initial seed."
    - The same paper, page 23: "Question 8.2. Let n ≥ 4 and M be an arbitrary cluster monomial of type A_n. Are log-concavity and unimodality of its Laurent expansion independent of the choice of initial seed?"
    - Pages 2–3 (§1.2): "Unless otherwise specified, log-concavity of a Laurent polynomial refers to its coefficients along each coordinate direction, with all other exponents fixed. Unimodality is understood in the same way; see Definition 3.7."
    - Page 9, Definition 3.7: "We call f unimodal if, for every nonzero coordinate slice a = {a_q}_{q∈ℤ}, we can choose an integer q₀ such that a_q ≤ a_{q+1} (q < q₀), a_q ≥ a_{q+1} (q ≥ q₀). Note that we choose q₀ after fixing the other exponents. Thus, different slices may have different modes." Definition 3.1 (page 7) says the same for sequences.
    - 2601.21496v4, page 22: "Conjecture 5.11. We conjecture that the following two statements hold. (1) The cluster monomials of type A_n with n ⩾ 4 are log-concave and unimodal. (2) [...] Namely, the log-concavity and the unimodality of cluster monomials are independent of the choice of the initial seed."
    - Chen's own definition of unimodality (2601.21496v4, (3.3), page 8) puts "there exists l_j ⩽ k_j ⩽ n_j" before "for any i₁, …, i_{j−1}, i_{j+1}, … i_m", which could be read as one mode per direction. The slice below has no mode at all, so it fails under either reading.
  - *Witness (from the run).* Use the coefficient-free decagon model with boundary edges equal to 1. The failing seed is (a, b, c, z, d, e, f) = (p₀₂, p₂₄, p₀₄, p₀₅, p₅₇, p₇₉, p₅₉) and M = p₁₈¹⁹ p₃₆. The slice fixes the exponents of (a, b, c, d, e, f) at (−11, 8, −9, 4, −19, 3) and varies z. The comparison seed is {13, 36, 68, 18, 16, 35, 08}.
  - *Recomputation.* The script is new, reusing the c0120-r1 Laurent arithmetic, and ran on the runner (`drive.py search`, 58 s).
    - All 35 diagonals were computed as Laurent polynomials in the failing seed by Ptolemy flips with exact division. All 210 four-point Ptolemy relations hold identically, and every diagonal has positive coefficients. The failing seed's seven diagonals are pairwise noncrossing, and 18 and 36 do not cross.
    - M has 1,050,198 terms. Its coefficient sum, 672,749,994,932,560,009,201, equals (sum for p₁₈)¹⁹ × (sum for p₃₆).
    - The slice is z⁻⁹, z⁻⁸, z⁻⁷ ↦ 145,013,136,840, 139,642,279,920, 145,013,136,840, that is C·(27, 26, 27) with C = 5,370,856,920. It is zero at z⁻¹⁰ and z⁻⁶. This matches the run's certificate exactly.
    - At q = −8, a_q² − a_{q−1}a_{q+1} = −1,528,843,514,920,929,979,200 = −53C² < 0, so the slice is not log-concave.
    - The slice is positive on an interval (no internal zeros) and strictly falls and then strictly rises, so no q₀ satisfies Definition 3.7: it is not unimodal. The unimodality test was checked on planted sequences: (2, 1, 2) and (1, 0, 1) fail, and (1, 3, 3, 2) and (5) pass.
    - Over all 6,704,569 coordinate slices of M in this seed, exactly 3 are not unimodal, all in direction z. The other two are (−10, 7, −8, 3, −19, 5), with values 40,281,426,900, 38,938,712,670, 42,966,855,360, and (−10, 6, −7, 2, −19, 6), with values 18,955,965,600, 18,324,100,080, 18,797,999,220. There are 100 log-concavity violations at nonzero points, and no internal zeros in any direction.
    - In the comparison seed, recomputed from scratch, M is the single monomial x₃₆ x₁₈¹⁹. Every nonzero slice is a singleton, so M is log-concave and unimodal there. The same holds in any fan seed by the paper's Theorem 1.3, which does not need to be invoked here.
  - *Verdict: HOLDS.*
    - It answers Question 8.2 negatively for unimodality as well as for log-concavity, so Conjecture 1.1(2) and Chen's 5.11(2) fail for each property separately. The same M is unimodal and log-concave in the comparison seed and fails both in the failing seed.
    - It also refutes the unimodality half of Chen's Conjecture 5.11(1) (= Conjecture 1.1(1)), in the all-seeds scope used for c0120-r1. The merged c0120-r1 witness refutes only log-concavity: its slice 189,189, 93,522, 48,048 is decreasing, hence unimodal. The same caveat applies as there: if 5.11(1) were read as a statement about fan seeds only, Theorem 1.3 proves it and this witness does not refute it. The text of 5.11(2) and Question 8.2 shows that arbitrary initial seeds are meant.
    - The failing seed is not a fan (no vertex lies on all seven diagonals), so it does not contradict Theorem 1.3.
  - *Novelty (December 3, 2026).*
    - the-omega-institute/trureturing #34246 (Question 8.2, November 25, 2026, still open; three comments, the last on November 25) probed A₄ to A₆ through total monomial degree four. It found "no seed disagreement" and left the question unresolved. This M is in A₇ with degree 20.
    - GitHub issue search for both arXiv ids, "Chen Question 8.2", "cluster monomial unimodal" and "unimodality cluster monomial seed" returned only #34246. One further query hit the secondary rate limit and was not retried.
    - The file trees of open-math-agents, 1337isnot1337, mxym/math, Javiops, kolinhuang0427, s66lem, sparklesviii23 and PrincipiaMathOrg have no matching folder. trureturing's tree listing is truncated, so it was covered only by the issue search.
    - lefttosolve returns 404 for both papers. DataCite lists only the two arXiv papers. Zenodo phrase searches found nothing relevant. A web search found no reported counterexample.
    - The arXiv versions are unchanged: 2610.09312 is at v3 (November 11, 2026) and 2601.21496 at v4 (May 13, 2026).

- **c0115-r1, the Z_{p^s}-linear GH rank-and-kernel conjecture, run on the corrected statement. Added on December 3, 2026.**
  - *Definitions, read on rendered pages.*
    - Published [6], Des. Codes Cryptogr. 92 (2024), page 2 of the open-access PDF: the codes are C = Φ_s(𝒞) for a Z_{p^s}-additive 𝒞 of type (n; t₁, …, t_s), with Carlet's Gray map φ_s(u) = (u_{s−1}, …, u_{s−1}) + (u₀, …, u_{s−2})Y_{s−1}. "Two codes of length n over Z_p, C₁ and C₂, are equivalent if there is a vector a ∈ Z_p^n and a permutation of coordinates π ∈ S_n such that C₂ = {a + π(c) : c ∈ C₁}." The conjecture is on page 20 (quoted in `targets/c0115/statement-corrected.md`) and compares codes of the same length with any s.
    - Citing paper (2610.18409v1): Definition 3.1 (page 7), "A code H^{t₁,...,t_s} with s ≥ 2 is called reduced if t₁ ≥ 2". Theorem 7.2 (page 17): two reduced codes of the same length are equivalent if and only if s = s′ and t_i = t′_i. Corollary 7.9 (page 20) says the equivalence notions of [8], [19, 6] and the citing paper give the same classification.
  - *The pair.* A = H^{3,4,0} (s = 3) and B = H^{2,1,2,2} (s = 4).
    - Both have t + 1 = Σ (s − i + 1) t_i = 17, so t = 16 and length 2^16.
    - Both are reduced (t₁ ≥ 2) and nonlinear: for p = 2, the only linear reduced codes have s = 2 and t₁ = 2, and the kernel dimension 8 is below 17.
    - The types differ, so by Theorem 7.2 the codes are inequivalent. The run's construction is the canonical generator matrix (all-ones row, then t₁ − 1 rows of order 2^s, t₂ rows with entries in 2Z, and so on, with all columns) under Carlet's Gray map.
  - *Recomputation.* The script is new and ran on the runner (`drive.py search`, 378 s). Both codes were built as 131,072 explicit binary words of length 65,536.
    - Rank: bit-packed elimination gives 51 for both.
    - Kernel: exact. Membership in C uses an injective 64-coordinate projection plus a full-vector comparison, and every codeword was tested as a kernel candidate after a 64-word prefilter. |K| = 256, so the kernel dimension is 8, for both.
    - Kernel blocks: 128 blocks of 512 coordinates in each code. The local rank is 11 on every block of A and 14 on every block of B. This profile is invariant under translation and permutation, so it gives an independent proof of inequivalence.
    - Controls: H^{1,0,3} is linear with rank = kernel dimension = 6. H^{2,0,0} has kernel dimension 3, as in FVV Example 4.2. The Z₄ code H^{3,2} has rank 9 and kernel dimension 6, as the Z₄ formulas give.
  - *Formula checks.*
    - The Z₈ closed rank formula gives 51 for A, and Wang–Shi's Theorem 1 with their Table 3 (ρ₄, transcribed from the rendered page 14) gives 51 for B.
    - The FVV kernel formula ker = σ + Σt_i (arXiv:1801.05189, Theorem 4.2, rendered pages 12–13, σ = 1 for reduced codes) gives 8 for both.
    - The local ranks agree with the descent to H^{3,4} (rank 11) and H^{2,1,2} (rank 14) proved in Bhunia, arXiv:2610.00142v2, and restated in Wang–Shi §3.4.
  - *Earlier results, and why the verdict is KNOWN.*
    - X. Wang and M. Shi, "The rank of Z_{2^s}-linear Hadamard codes", arXiv:2610.34730. v1 is from October 26, 2026 and already has the Z₁₆ coefficient table; v2 is from November 19, 2026. In v2, §5 (rendered page 16) states: "the two codes H^{2,8,0,2} and H^{5,0,7,0}, which have the same total rank 674 and the same kernel dimension 13". It also gives H^{2,1,0,4,0} and H^{2,0,3,1,1}, both of length 2^21 and kernel dimension 8, with I₅ starting at 175 for both. In each pair the types differ and are reduced, so the codes are inequivalent by Theorem 7.2.
    - These pairs refute the published conjecture at t = 33 and t = 21, even with s fixed. Wang–Shi use them only to illustrate their rank-sequence invariant, and they do not mention the conjecture of [6].
    - I recomputed the s = 4 pair from their Table 3: rank 674 and kernel dimension 13 for both, with t = 33. The s = 5 pair's ranks were not recomputed, because their Table 4 was not transcribed.
    - No paper found proves that rank and kernel classify the codes for p = 2 across all s. Wang–Shi report that they do classify the Z₄ and the Z₈ families each on their own. [6] reports a check only for t ≤ 11 when p = 2.
  - *Verdict: KNOWN (in substance).* The run's pair is correct and refutes the conjecture as published. It is smaller (t = 16) and mixes s = 3 with s = 4. Whether t = 16 is the smallest failing length was not checked; [6] rules out t ≤ 11.
  - *Searches.*
    - Semantic Scholar and OpenAlex citations of the DCC paper: 13 citing works in OpenAlex, of which the relevant ones are Bhunia's four 2026 preprints and 2610.18409. Wang–Shi was found through arXiv search.
    - The zbMATH API was tried and returned no usable result.
    - GitHub issue searches for the arXiv ids and topic phrases, and the trees of the AI-result repositories, turned up nothing relevant. Lefttosolve returned 404 for all three ids. Zenodo lists only FVV 2019.

## What this changes

Nothing else in this folder was edited. If the run records are updated:

- c0035 is verified by hand but already known (Javiops/conjeturas-resultados, December 1, 2026). c0105 and c0110 are verified by hand but already known (see their novelty lines).
- c0105 also refutes the citing paper's Conjecture 6.2.
- c0110 should carry the caveat that Saegusa's original wording has not been read.
- c0522 should not be listed as a counterexample: its witness is disconnected.
- c0413 can be listed as verified by hand.
- c0599 should move to "already known": it is the k = 28 case of arXiv:2610.39461v1, Theorem 1.3.
- c0399-r2 and c0399-p1 are generic but disconnected: at most a note that 2610.02548's Conjecture 1.2 should say "connected". c0061-p1 holds as a second witness. c0168-r1 is KNOWN (Van Ness; Wang–Zhu).
- c0467-r1 holds (Stapledon 12.2 refuted, no prior record found). c0084-r2 is weak until BG03 is read. c0202-p1 is not a counterexample.
- c0120-r1 holds: it refutes Chen's Conjecture 5.11(1) for arbitrary initial seeds and answers Question 8.2 negatively. c0084-r4 duplicates r2; the corrected c0084 statement uses the coset (G/P) form.
- c0121-r2 holds: the same family of problem as c0120-r1, but with a slice that is not unimodal (27C, 26C, 27C). It refutes the unimodality half of Chen's Conjecture 5.11(1), which c0120-r1 does not, and answers Question 8.2 negatively for unimodality too (M is a single monomial in the comparison seed).
- c0115-r1 is correct but KNOWN in substance: Wang–Shi (arXiv:2610.34730v2, November 19, 2026) already list inequivalent reduced Z_{2^s}-linear Hadamard codes with equal rank and kernel (t = 33 and t = 21). Our pair (t = 16, s = 3 against s = 4) is smaller and could be reported as a note, not as a first refutation.
- c0399 should not be listed as a counterexample. Its witness is a nongeneric labeling, which Chin's definition excludes, and it lies in a case that 2610.02548v1 proves.
- c0061 (round 1) should not be listed as a counterexample to Stanley's conjecture, but c0061-r2 is one: λ = (10,8,6,4,2,0) in six variables. Makhlin's monomial question survives at that λ.
- The round-1 line below on c0061 is superseded where it disagrees.
- c0061 should not be listed as a counterexample to Stanley's conjecture. At most it is a note that the paraphrase in 2610.41155v1, §1.3, and in the symmetric functions catalogue, omits the fixed number of variables.

- **c0084-r3 (Boe–Graham parabolic lookup conjecture).** Recorded from the automatic audit (`audit/c0084-r3.md`), not a separate recomputation: the witness lives in an affine Weyl group, while BG03's conjecture concerns finite type, and the run used the uncorrected extracted statement (the corrected one, `targets/c0084/statement-corrected.md`, was written after it started). Not a counterexample to the conjecture as posed. Verdict: FAILS (outside the conjecture's setting).

- **c0084-r5 (Boe–Graham parabolic lookup conjecture).** Recorded from the automatic audit (`audit/c0084-r5.md`): the same weakness as c0084-r2 and r4. The witness needs the citing paper's "upward neighbour that also belongs to M_J" test; a single reflection reaches a coset of positive defect, so under the G/P Bruhat-graph form (Carrell–Kuttler's restatement, used in `targets/c0084/statement-corrected.md`) it is not a counterexample. Verdict: HOLDS-WEAK. The runs on the corrected statement (c0084-o1 to o3) decide this target.

- **c0467-p1 (Stapledon Conjecture 12.2), second witness.** Recorded from the automatic audit (`audit/c0467-p1.md`: independent check REFUTES, hypothesis screen clean), not yet recomputed by hand. The paired replicate found a variant of c0467-r1's construction: the same group S₃ × C₅ and the same first summand, joined with a second polytope of ten points (±1, ēⱼ, 1) in ℤ ⊕ Λ ⊕ ℤ, Λ = ℤ⁵/ℤ(1,1,1,1,1). It supports c0467-r1 and is not a separate result.

- **c0467-r2 (Stapledon Conjecture 12.2), third witness.** Recorded from the automatic audit (`audit/c0467-r2.md`: independent check REFUTES, hypothesis screen clean), not yet recomputed by hand. Another replicate rebuilt the same family: S₃ × C₅, the same first summand Q, freely joined with the simplex on e₁, …, e₁₀ in a lattice L = ℤ¹⁰ + {(a, −a)/3 : Σaᵢ ≡ 0 mod 3}. Three independent replicates (c0467-r1, -r2, -p1) reaching the same mechanism supports c0467-r1; it is not a separate result.

- **c0084-p2 (Boe–Graham parabolic lookup conjecture).** Recorded from the automatic audit (`audit/c0084-p2.md`): like c0084-r3, the witness is in affine type A, outside BG03's finite-type conjecture and outside the citing paper's affine Grassmannian theorem; it refutes only an extrapolation of the extracted statement. Verdict: FAILS (outside the conjecture's setting).

## Statement corrections checked against the originals (December 3, 2026)

These are the four corrections drafted for selection 3. Each was read against the rendered original. Each `targets/<cid>/statement-corrected.md` now ends with a paragraph marked "Added by a person after reading the original", and was copied over `targets/<cid>-r1/statement.md`; none of the four r1 runs had started.

- **c0115 (Bhunia–Fernández-Córdoba–Vela–Villanueva, rank and kernel classify the Z_{p^s}-linear GH codes).** The draft was wrong. It quoted the arXiv preprint (2203.15407v1, page 21), which states the conjecture for p = 3 and t ≥ 11 only. The citing paper's reference [6] is the published version (Designs, Codes and Cryptography 92 (2024), doi:10.1007/s10623-023-01325-2). On page 20 of its open-access PDF, that version says "We conjecture that this is true in general, for any t ≥ 3 and p prime", after checks for p = 2 (t ≤ 11), p = 3 (t ≤ 10) and p = 5 (t ≤ 8). The extracted statement's scope (any prime) is therefore right, and the target stands. The rewritten paragraph quotes the published text. Using the citing paper's Corollary 7.8, it phrases a counterexample as two different nonlinear reduced codes of the same length p^t, with t ≥ 3, that have equal rank and equal kernel dimension. Primes p ≥ 7 at small t are unchecked. The draft's sentence ruling out other primes was removed.
- **c0138 (Müller–Taktikos approximation gain below 3/2).** Right in substance. The quotes of Definition 2.6 (page 13) and the closing conjecture (page 16) match the rendered pages of 2601.11376v2. Definition 2.6 puts ln min(p^s, kq^s) in the numerator, while the paper's own proofs (pages 13 and 15) and the citing paper use the larger term, log c. One condition, min(p^s, kq^s)² > (|d|pkq)³, covers both readings. Three edits were made. The second reading is now written as a formula, not as "b": at 2/1 for 25^{1/3}, the smaller non-|d| term is a. "At least 3/2" became "exceeds 3/2", and a note shows that equality is impossible under the hypotheses. A last note says that gcd(p, k) = 1 comes from the citing paper; the original divides by g_n = gcd(kq³, d) instead (page 4), so the target is a sub-case.
- **c0274 (Lam, Conjecture 8.10).** Right: Lam's Section 8 (arXiv:2412.06705v4, page 30) opens "In this section we consider an affine oriented matroid (M, 0)", with no further hypothesis. The conjecture is therefore posed for all affine oriented matroids, and only non-realizable ones can refute it. One quote was fixed. Rendered at 220 dpi, Conjecture 8.10's matrix is barred, \overline{⟨·,·⟩}_B, which on page 31 means that b_E = 1. A sentence was added saying this leaves (1) unchanged, because the bounded block and both sides of (1) are free of b_0. Another notes that the citing paper's assumption that M is simple is narrower than Lam's.
- **c0275 (Eberhardt–Mautner, Conjecture 1.12).** Right: the open statement is Conjecture 1.12, for generic (normal crossing) affine oriented matroids, and real arrangements are covered by the citing paper's Theorem 1.4. The citing paper's [EM26] is the published version (Algebraic Combinatorics 9 (2026) 499–512, doi:10.5802/alco.474), and the quotes now come from its pages 499, 501 and 502. The draft had quoted the preprint, whose wording differs ("any d hyperplanes with nonempty intersection", "S_q(C)").
  - The exponents reconcile. The published exponent β(M/K)μ⁺(M(K)*), with M(K) the restriction (page 507), is exactly the citing paper's β(M_{0,K})μ⁺((M_0^K)^*).
  - The preprint's μ⁺(K) is a different number in general (for M(K) = U_{2,3}, 2 against 1), and the published version supersedes it. Witnesses should be checked against (2) only.
  - Two further notes were added. EM's genericity condition is equivalent to the citing paper's Definition 5.1. EM's Appendix A.2–A.3 already verified two non-realizable examples: the pseudoline arrangement on the cover of Oriented Matroids and a Vámos lifting.

Three lines of `selection-3.md` are now out of date and were not edited. Line 93 says c0115 is for p = 3 only, and line 126 says deciding c0115 needs t ≥ 11. Line 95 says the c0275 exponents were not reconciled.

## Extensions of merged results

Three extensions of folders already merged in this repository, proposed by a follow-up model (GPT-6.2 Astra) without computation. Each claim was treated as wrong until it was recomputed exactly. The scripts were new, ran on the runner through `drive.py sandbox` (300 s), and were checked with planted defects. Statements were read on rendered pages. Added on December 3, 2026.

- **E1. Chains of the Benedetti–Menara witness (`results/normal-complexes-hirsch-fd1`).**
  - *Construction.* Take t copies of Δ = {012, 123, 034, 025, 145, 345, 036, 136, 056, 156} and glue boundary edge 35 of copy i to boundary edge 01 of copy i + 1. Both orientations were built: 3 → 0, 5 → 1, and 3 → 1, 5 → 0.
  - *Computed, t = 1 to 10, both orientations, identical results.*
    - n = 5t + 2, with 10t facets and 18t − (t − 1) edges, so only the glued edge is identified.
    - Every facet has three distinct vertices, and no two facets have the same vertex set.
    - The complex is pure, normal (the star of every face, including the empty face, is connected in the dual graph) and has fd = 1.
    - The diameter, by BFS from every facet, is exactly 6t − 1. It is realized by 012 in the first copy and 345 in the last.
    - diam/n = 0.714, 0.917, 1.000, 1.045, 1.074, 1.094, 1.108, 1.119, 1.128, 1.135 for t = 1, …, 10, tending to 6/5. It exceeds 1.05n from t = 5 (n = 27, diameter 29).
  - *Controls.* Gluing at one vertex only is rejected as not normal. Two triangles meeting at a vertex are rejected as not normal. A strip of 8 triangles has diameter 7 = n − 3 and fd = 0. The single copy reproduces the merged certificate (diameter 5, fd = 1).
  - *What the paper says* (arXiv:2611.08071v1, page 2, rendered): "However, all known counterexamples to such a linear bound exceed it only by a small constant factor: to our knowledge, no pure normal complex is known whose dual graph has diameter larger than 1.05n, and whether such complexes exist is still open [San13, §5]."
  - *Context.*
    - The 1.05 matches Santos's survey (arXiv:1307.5900, text layer, not rendered), whose introduction says the known counterexamples exceed the Hirsch bound "by a constant and small factor (25% in the case of unbounded polyhedra, 5% for bounded polytopes)". Santos's §5, the reference given, sets a larger target: "Even the construction of polytopes (or pure, normal simplicial complexes, for that matter) with diameter exceeding 2n seems an extremely ambitious goal at this point."
    - Hähnle's conjecture (quoted in Criado–Santos, arXiv:1603.06238) bounds normal (d − 1)-complexes by dn, that is 3n here.
    - Benedetti–Menara's own Main Theorem B gives 2(n − 3) for these complexes. The chain is consistent with all three.
    - Criado–Santos's superlinear constructions are pure complexes and pseudo-manifolds, not normal ones.
  - *Verdict: HOLDS, modestly.* The chain is a pure normal 2-complex with fd = 1 and diameter larger than 1.05n for every t ≥ 5, approaching 1.2n. This answers, in the positive, the existence question as worded on page 2.
  - *Caveats.*
    - The construction is elementary. Chaining any normal complex along a ridge gives the ratio (δ + 1)/(n − d + 1) in the limit, which is above 1 for any non-Hirsch example. In dimension 2 this may be folklore that the authors' "to our knowledge" overlooks.
    - It does not approach Santos's 2n, and it says nothing about polytopes.
    - Prior work searched: GitHub issues for the arXiv id and the authors (only trureturing #29020, about Question 9.1, which is unrelated), and a web search. Nothing found.
- **E2. Pushing the quandle-ring idempotent into one conjugacy class (`results/quandle-ring-idempotent-augmentation`).**
  - *Construction.* F_g(i, j) = (g(i), j + 1) on {0, …, 4} × ℤ/30, a permutation of 150 points.
  - *Computed.*
    - g ↦ F_g is injective on A₅. Every F_g has cycle type 30⁵, so all 60 images lie in one conjugacy class C of S₁₅₀, and they are odd permutations.
    - F(y x y⁻¹) = F(y) F(x) F(y)⁻¹ holds for all 3,600 pairs, so the image is a subquandle.
    - The pushforward F_*(u), squared with every product computed in S₁₅₀ (not through A₅), equals F_*(u). It is nonzero with augmentation 0. A planted change of one coefficient breaks idempotence.
    - Since the product of two image elements stays in the image, ℤ[image] is a subring of ℤ[C], so the subquandle inclusion suffices. The direct computation confirms it.
  - *C is connected.* C is closed under conjugation, so ⟨C⟩ is a normal subgroup of S₁₅₀ containing odd permutations, hence all of S₁₅₀. Inn(C) acts by conjugation by ⟨C⟩, which is transitive on C. This step is a proof, not a computation.
  - *Scope in the sources* (rendered).
    - ENS (arXiv:2207.09257v1) poses Conjecture 6.2 for every quandle and does not single out connected ones. Their page 2 calls the data support for "triviality of idempotents of integral quandle rings of finite latin quandles", which is their separate Conjecture 3.10 of [8].
    - Ta (arXiv:2610.20306v1, page 2): "While the idempotent conjecture is false in general, Conjectures 1.1 and 1.2 remain open in general." Ta does not name connected quandles as a separate case either. C is not semi-latin (x commutes with x⁷, which lies in C), so it is outside Ta's semi-latin setting too.
  - *Verdict: HOLDS, as a strengthening.* ENS Conjecture 6.2 fails already for a finite connected quandle, C with |C| = 150!/(30⁵·5!).
  - *Caveats.*
    - This is not a new refutation: the conjecture as posed has no connectedness hypothesis, and our merged result already refutes it.
    - The embedding trick is elementary and works for any finite group in place of A₅, given a large enough cyclic factor.
    - Prior work: GitHub issue search for the ENS id and for "quandle ring idempotent augmentation" turned up nothing relevant. The web search found the Jabłonowski counterexamples to the idempotent conjecture (Alexander quandles, which satisfy 6.2), and nothing on augmentation 0 for connected quandles.
- **E3. Hlavinka's page 49 refinement (`results/hlavinka-weak-boolean-patterns`).**
  - *The statement* (arXiv:2611.12751v1, page 49, rendered, after the proof of Lemma 5.4): "Indeed, a refinement of the argument above (which we omit due to space and relevance to the work writ large) shows that if w admits a reduced expression which uses every elementary transposition but one at most 3 times, and which uses the remaining transposition only twice, then any single letter deletion of w is weak 3-boolean."
  - *Computed.*
    - W = w ⊕ 321 = 5 6 4 3 7 11 10 9 8 2 1 14 13 12 ∈ S₁₄ is the product of w's 30-letter word followed by s₁₂s₁₃s₁₂. The word has length 33 = inv(W), so it is reduced. Its letter counts are s₁ to s₁₀ three times each, s₁₁ never, s₁₂ twice and s₁₃ once, so the refinement's hypothesis holds literally.
    - Deleting the entry 7 gives D = 5 6 4 3 10 9 8 7 2 1 13 12 11 = w′ ⊕ 321, with inv(D) = 31. The count alone does not exclude D, since 31 ≤ 3 × 12.
    - D is not weak 3-boolean, because D maps {1, …, 10} to itself. Each letter of a reduced word adds one inversion of D. A letter s₁₀ would swap a value ≤ 10 with a value > 10, an inversion D does not have, so s₁₀ never occurs. The word then splits into commuting parts, and its s₁ … s₉ part is a reduced word for w′. Since inv(w′) = 28 > 27 = 3 × 9, some letter occurs at least four times.
  - *Verdict: HOLDS-WEAK.* This refutes the refinement as literally worded. But the witness is decomposable: the letter used twice sits in a separate block and plays no role in the failure. A search for an indecomposable witness found none: dropping one letter of w's word and keeping it reduced never left an entry in at most one inversion.
  - *Caveats.*
    - The refinement is an unnumbered remark whose proof is omitted, so this is a correction to a side claim. It is not a new refutation of Conjecture 5.5, which the merged witness already refutes.
    - Prior work: GitHub issue search for the arXiv id and for "weak boolean permutation pattern" turned up nothing relevant. The web search found only the paper itself and Gao–Hänni.

- **E4. f004-r1: Hlavinka's Conjecture 5.5 for k ≥ 4, and a family for every k ≥ 3 (`results/hlavinka-weak-boolean-patterns`; target f004). Added on December 3, 2026.**
  - *The run's k = 4 witness, recomputed* (runner, `drive.py sandbox`). Apply the word R³R⁻(7, 8)L³L⁻ as position swaps from the identity of S₁₅, with R = (9, 11, 13, 10, 12, 14, 8), L = (2, 4, 6, 1, 3, 5, 7) and B⁻ = B without its last letter.
    - The product is w = 15 14 6 5 4 3 1 2 7 13 12 11 10 9 8.
    - The word has length 56 = inv(w), so it is reduced, and each of s₁, …, s₁₄ occurs exactly 4 times.
    - The entry 7 lies in exactly 2 inversions, with 15 and 14. Deleting it gives w′ = 14 13 6 5 4 3 1 2 12 11 10 9 8 7, with inv(w′) = 54.
    - A word over s₁, …, s₁₃ using each letter at most 4 times has at most 52 letters, so w′ is not weak 4-boolean. The claim is correct as stated.
  - *A family for every k ≥ 3.* Put n = 4k − 1 and use two bipartite Coxeter words:
    - L = (2, 4, …, 2k − 2, 1, 3, …, 2k − 1) on s₁, …, s_{2k−1}.
    - R = (2k + 1, 2k + 3, …, 4k − 3, 2k + 2, …, 4k − 2, 2k) on s_{2k}, …, s_{4k−2}.
    - The word R^{k−1}R⁻(2k − 1, 2k)L^{k−1}L⁻ uses every letter exactly k times. Its product is w_k = (4k−1, 4k−2, 2k−2, 2k−3, …, 3, 1, 2, 2k−1, 4k−3, 4k−4, …, 2k).
  - *Proof for all k ≥ 3.*
    - By Steinberg's theorem, the alternating word c₊c₋c₊c₋… with h factors is a reduced word for w₀ in a finite Coxeter group, where h is the Coxeter number. In S_{2k}, h = 2k, so L^k = w₀ on positions 1, …, 2k and R^k = w₀ on positions 2k, …, 4k − 1.
    - Since L ends in s_{2k−1} and R in s_{2k} (each commuting with the rest of its parity class), the word equals w₀^{[2k,4k−1]} s_{2k} · s_{2k−1}s_{2k} · w₀^{[1,2k]} s_{2k−1}. Following positions through this product gives the one-line formula above.
    - Counting inversions block by block gives inv(w_k) = (8k − 5) + C(2k−4, 2) + 2(2k − 4) + C(2k−2, 2) = 4k² − 2k = k(n − 1). That equals the word length, so the word is reduced.
    - The entry 2k − 1 is inverted only with 4k − 1 and 4k − 2. Deleting it leaves k(n − 1) − 2 inversions on n − 1 entries. That exceeds the capacity k(n − 2) exactly when k ≥ 3.
    - So weak k-booleanness is not closed under patterns for any k ≥ 3, and Conjecture 5.5 fails for every k ≥ 3. For k = 2 the deletion gives exactly 2(n − 2), consistent with the paper's Lemma 5.4.
  - *Computation.* On the runner, for every k = 2, …, 40: the product equals the closed form, the word is reduced, every letter occurs k times, the entry 2k − 1 lies in 2 inversions, and the deletion exceeds the capacity exactly for k ≥ 3. A non-reduced word is detected as a control.
  - *Relation to the merged result.*
    - The family's k = 4 member is exactly the run's witness.
    - Its k = 3 member, 11 10 4 3 1 2 5 9 8 7 6, is the inverse of our merged witness 5 6 4 3 7 11 10 9 8 2 1. Inversion reverses reduced words and preserves the weak k-boolean property and pattern containment.
    - So the family is the merged witness carried to every k.
  - *Prior work.*
    - Gao–Hänni, "Boolean elements in the Bruhat order", Combinatorial Theory 5(3) (2025) #13, page 18 (rendered) prove that strong k-booleanness is not a pattern condition for k ≥ 3. They ask "Question 4.5. Is there another notion of k-boolean permutations that can be characterized by pattern avoidance, for general k?" The family shows that Hlavinka's weak notion is not such a notion, for any k ≥ 3. (The arXiv v1 of Gao–Hänni has no Question 4.5.)
    - Tenner's "Repetition in reduced decompositions" (arXiv:1106.2839) and "The range of repetition in reduced decompositions" (arXiv:2002.10503) bound repetitions by 321- and 3412-patterns and compute, one letter at a time, the minimum number of occurrences of σ_k. Neither treats a simultaneous cap on all letters.
    - OpenAlex lists no citing works for Hlavinka (arXiv:2611.12751). Of the 8 works citing Gao–Hänni, the only one about this notion is Hlavinka itself.
    - GitHub issue search for "weak k-boolean", "weak 4-boolean" and "Hlavinka Conjecture 5.5", and the trees of the AI-result repositories, turned up nothing but our own folder. Lefttosolve's page for the paper lists only the abstract-level statement. Semantic Scholar was rate-limited and is not counted.
  - *Verdict: HOLDS.* The k = 4 claim is correct, and the family refutes Conjecture 5.5 for every k ≥ 3. A merged update of `results/hlavinka-weak-boolean-patterns` could state the all-k result, with the proof above and the k = 2, …, 40 computation.
- **E5. f005-r1: Benedetti–Menara Question 9.3 for 3-dimensional complexes (d = 4; target f005). Added on December 3, 2026.**
  - *Statement, rendered page 21 of arXiv:2611.08071v1.* "Question 9.3. Do normal complexes with fd(∆) = 1 satisfy the Hirsch bound? By Main Theorem B and Proposition 8.3, the maximum of diam(∆) over normal 3-dimensional complexes with fd = 1 on n vertices lies between n − 7 (for n ≥ 14) and 2(n − 4)." Proposition 8.3 (page 17) gives the family M_{n,4} with diam = n − 7. The paper reports no normal fd = 1 complex above the Hirsch bound in this dimension.
  - *The witness, recomputed* (runner, `drive.py sandbox`; new general-dimension code). The complex has the 14 facets 0127, 0257, 1237, 0258, 1367, 0568, 1368, 0368, 1568, 0348, 1569, 0349, 1459, 3459 on n = 10 vertices.
    - The facets are distinct 4-sets, so this is a pure simplicial 3-complex, with f-vector (1, 10, 37, 40, 14).
    - It is normal: for every face, including the empty one, the facets containing it induce a connected subgraph of the dual graph.
    - fd = 1: the only face with a non-flag link is the empty face (missing triangle 013, whose edges are all present), and every nonempty face has a flag link (every clique of its 1-skeleton is a face).
    - The diameter, by BFS from every facet, is 7, realized by 0127 and 3459, against n − d = 6.
    - Controls: our 2-dimensional witness again gives normal, fd = 1 and diameter 5. Two tetrahedra sharing a vertex are rejected as not normal. A stacked 3-ball is flag (fd = 0) with diameter 3. The boundary of the 4-simplex gives fd = 3, because the link of an edge is an empty triangle.
  - *Holmes's 3-dimensional examples have fd = 2.* B. Holmes, arXiv:1611.07354v3 (published in EJC 2018 as "On the diameter of dual graphs of Stanley–Reisner rings and Hirsch type bounds on abstractions of polytopes"), works with (S₂) complexes, which by his Theorem 2.16 are the normal ones. I built his d = 4 complexes from the rendered figures and proofs.
    - Figure 8 (page 15) has 18 facets on A–H: n = 8, diameter 6 = n − d + 2, normal, fd = 2. The link of vertex H has the missing triangle ABF with all edges present.
    - Proposition A.12 (Figure 8 plus EFGI) gives n = 9, diameter 7, fd = 2.
    - Proposition A.13 (appending EFGx₁, FGx₁x₂, …), for j = 1, …, 4, gives diameter n − d + 2 with fd = 2.
    - Theorem 5.1 (k copies glued facet to facet, EFGH of one copy to ABCD of the next), for k = 2 and 3, gives n = 4k + 4, diameter 6k and fd = 2.
    - All are normal and violate Hirsch by more than the witness does, but none has fd = 1. Holmes never computes fd.
  - *Other prior work.*
    - OpenAlex lists no works citing Benedetti–Menara. It lists six citing Holmes's EJC paper, all in commutative algebra; I read only their titles, not their constructions.
    - Santos's survey says nothing about flag deficiency.
    - In the AI-result repositories, s66lem/conjectures has a folder on Benedetti–Menara Conjecture 7.1 (r = 2), and trureturing has a refutation of normality preservation under flag completion (the paper's Question 9.1). Neither concerns Question 9.3.
    - GitHub issue searches for the question and for "locally flag normal complex Hirsch" found nothing. Lefttosolve's page for the paper lists only the abstract.
  - *Verdict: HOLDS, with a caveat on scope.* The complex is a genuine negative answer to Question 9.3 in dimension 3, the dimension the paper's sentence after the question has in view. No earlier fd = 1 example was found: Holmes's 3-dimensional examples all have fd = 2. The caveat is that the six works citing Holmes were checked by title only.
  - *Not done.* I did not check whether chaining the witness raises the ratio above 1. It violates Hirsch by 1 at n = 10.
- **E6. f008-r1: Chen's Conjecture 3.10 in rank 5 (target f008). Added on December 3, 2026.**
  - *Statement, rendered page 10 of arXiv:2601.21496.* "Conjecture 3.10 ([CHS26, Conjecture 5.5]). The cluster monomials of type A_n (n ⩾ 3) are log-concave." As in the corrected statement, log-concavity is with respect to the initial cluster, and the initial seed is arbitrary. The conjecture is one statement for all n ≥ 3. The paper proves n = 3 (Theorem 5.1), and arXiv:2610.09312 proves it for fan seeds in every rank.
  - *Recomputation* (runner, the c0120/c0121 Ptolemy code).
    - Setup: octagon with boundary edges 1, and the initial cluster (a, b, c, d, f) = (p₀₄, p₁₃, p₁₄, p₄₆, p₀₆). This is a valid triangulation and not a fan.
    - All 20 diagonals were computed as Laurent polynomials. All 70 Ptolemy relations hold and every coefficient is positive.
    - 27 and 35 do not cross, and {02, 25, 26, 27, 35} is a triangulation, so M = p₂₇·p₃₅²⁴ is a cluster monomial.
    - M has 9,776 terms. Its coefficient sum equals the product formula.
    - The row with (a, b, d, f)-exponents (−8, 7, −16, 7) is 85,189,605,930, 26,293,088,250, 8,413,788,240 at c⁻⁹, c⁻⁸, c⁻⁷, which is 1,051,723,530 · (81, 25, 8). At c⁻⁸, a² − a₋a₊ = −25,440,814,821,780,200,700 < 0, so M is not log-concave there.
    - M has 12 violations in total, all in the c direction. The row is decreasing, so unimodality is not violated.
    - For this pair, p₂₇·p₃₅^m first fails at m = 24. This is consistent with our earlier exploratory search, which found nothing in A₅ up to degree 10.
  - *Relation to our merged result.*
    - It is the same phenomenon as c0120-r1 in a smaller rank: a non-fan seed, and a product of two compatible cluster variables with one of them to a high power, failing in one coordinate direction.
    - As printed, Conjecture 3.10 (n ≥ 3) and Conjecture 5.11(1) (n ≥ 4) are single statements over all ranks, and the merged A₇ witness already refutes both. This witness refutes nothing that the merged result leaves standing.
    - What it adds is the rank: the conjecture fails already in type A₅, so the smallest failing rank is 4 or 5 (n = 3 is proved).
    - It also refutes the corrected f008 target, ranks 4 to 6, at n = 5. Rank 4 remains open.
  - *Prior work.*
    - trureturing #34246 probed A₄ to A₆ only up to total degree 4.
    - OpenAlex lists one work citing 2601.21496, namely 2610.09312.
    - GitHub issue searches found only a lefttosolve review of the Chen–Huang–Sun paper (2408.03792) that does not concern this conjecture. The AI-result repositories have nothing on it.
  - *Verdict: HOLDS* as a rank-5 counterexample. It is a strengthening of the merged result in rank, not a new refutation of the conjecture as printed.
- **E7. Rank 4 search: Chen's Conjecture 3.10 in type A₄ (the heptagon). Added on December 3, 2026.**
  - *Why rank 4.* Rank 3 is proved (Theorem 5.1 of arXiv:2601.21496) and rank 5 fails (E6), so A₄ is the one rank left open. This is a systematic search. It found no failure, which is evidence and not a proof.
  - *Seeds.* The 42 triangulations of the heptagon fall into 4 classes under the dihedral group of order 14. The count was computed, not recalled. The classes are the fan {02, 03, 04, 05}, {02, 03, 04, 46}, the zigzag {02, 03, 36, 46}, and {02, 03, 05, 35}. The last is the only class with an internal triangle (035).
  - *Monomials, fixed before the run.* In each seed, p ranges over the 10 non-initial diagonals, and each product below is checked at every a = 1, …, 60.
    - Pure powers: p^a.
    - Pairs: p^a q^b for every non-initial q ≠ p compatible with p, with b = 1, 2, 3.
    - Triples: p^a q^b r^c for every pair {q, r} of non-initial diagonals compatible with each other and with p, with b, c ∈ {1, 2, 3}.
    - Initial diagonals are left out: multiplying by an initial variable only translates exponents.
    - In total there are 4,393 chains (40 pure powers, 708 pairs and 3,645 triples), that is, 263,580 products checked. A monomial whose exponents are all at most 3 is reached once for each choice of the powered factor, so there are somewhat fewer distinct monomials. Their number was not computed.
  - *Check.* Each monomial is tested for log-concavity in each of the 4 coordinate directions at every exponent (Definition 3.1 of arXiv:2610.09312v3), and internal zeros count as failures. Unimodality needs no separate pass. A positive log-concave row with no internal zeros is unimodal, and every unimodality failure contains a log-concavity failure where its valley begins.
  - *Method* (runner, `drive.py search`: four jobs of 258, 342, 414 and 718 s).
    - The Laurent polynomials of all 14 diagonals were computed by Ptolemy flips with exact integers. In each seed all 35 four-point Ptolemy relations hold as Laurent identities, and every coefficient is positive.
    - The exchange matrix B has determinant 1 in all four seeds. So the map from F-polynomial exponents u to Laurent exponents, e₀ + B·u, is one-to-one, and each Laurent coefficient of M is a single coefficient of the product of F-polynomials.
    - Products were computed as dense float64 arrays in u-coordinates, at most 67⁴ entries. The direction e_j becomes the integer shift B⁻¹e_j. All coefficients are sums of positive terms, so there is no cancellation.
    - A point is flagged if c² ≤ (1 + 10⁻⁹)·c₋c₊. Flagged points that are not clear failures were to be settled in exact arithmetic, but none arose.
  - *Validation.*
    - E6 was reproduced with exact integers in the octagon seed. p₂₇·p₃₅^m first fails at m = 24, and M has 9,776 terms, with coefficient sum equal to the product formula. All 12 violations are in the c direction, and the row (−8, 7, −16, 7) is 85,189,605,930, 26,293,088,250, 8,413,788,240.
    - GPT-6.2 Astra wrote a second, independent implementation: Laurent polynomials by Schiffler's T-paths (not Ptolemy), and single rows by a pruned multinomial convolution. Run on the runner, its polynomials equal the Ptolemy ones for every diagonal in all 42 heptagon triangulations and in the E6 seed (608 seed–diagonal pairs). Its row code reproduces the E6 row.
    - The float pipeline was compared with an exact check in Laurent exponents, built on the T-path polynomials, for a ≤ 8 (pairs with b ≤ 2, triples with b = c = 1). All 7,336 products agree, though no violation occurred on either side.
    - In 174 planted defects, one coefficient of a real 4-dimensional product was divided by 3 or set to 0. 137 of these created violations. The float and exact counts agree on every plant, and the one float near-tie was, in exact arithmetic, not a violation.
    - At a = 60, 24 random rows (two diagonals per seed, each times a partner cubed) were recomputed exactly by the T-path row code. The worst relative error of the floats was 3.9 × 10⁻¹⁶, against the 10⁻⁹ flag margin.
    - The fan seed passes, as Theorem 1.3 of 2610.09312 requires.
  - *Result: no failure.* Across all 263,580 products there is no log-concavity violation, no internal zero, and no near-tie within 10⁻⁹, in any direction. So every row is also unimodal. The largest coefficient is about 9.2 × 10⁵³.
  - *A₅: does the E6 failure appear at a lower power with another second diagonal? No.* In the E6 seed, p₃₅^m alone and p₃₅^m · q^b were checked in exact integers, for every one of the 12 non-initial q compatible with 35, b = 1, 2, 3 and m ≤ 60.
    - Only q = 27 fails. It first fails at m = 24 for b = 1, m = 35 for b = 2 and m = 46 for b = 3, always in the c (p₁₄) direction.
    - The other 11 partners, and the pure power, have no failure up to m = 60.
    - Only p₃₅ was the powered diagonal, and only pairs were tried. Other powered diagonals and triples in the E6 seed were not checked.
  - *Where an A₄ failure would sit, and why there may be none.*
    - In the printed failing rows of the A₅ search, the whole nonzero row is short. It has 3, 5 and 7 entries for b = 1, 2 and 3, that is 2b + 1. So the failures sit at the edge of the support, as the search hypothesis assumed. This was observed only in the rows printed.
    - All the failures found so far (E6 in A₅; c0120-r1 and c0121-r2 in A₇) are in odd rank, in seeds with an internal triangle.
    - In odd rank B is singular, so distinct F-polynomial exponents can merge into one Laurent coefficient. In A₄ B is unimodular, and they cannot.
    - The merging explanation was proposed by Astra and is a hypothesis: whether merging produces the E6 row was not checked.
    - The one A₄ seed with an internal triangle, {02, 03, 05, 35}, was covered and passes.
  - *Not covered.*
    - Exponents a > 60.
    - Second or third factors with exponent above 3.
    - Products of four non-initial diagonals, which form a whole cluster disjoint from the seed.
    - Ranks above 5 apart from the merged A₇ results.
    - The screen is in floating point. It is exact in effect only because the measured error is more than six orders of magnitude below the flag margin and nothing was flagged.
  - *Verdict: NO COUNTEREXAMPLE FOUND* in the stated range. Rank 4 remains open, and the smallest failing rank is still 4 or 5.
- **E8. f011-r1: Stapledon's Conjecture 12.4 in the special case of a G-fixed interior lattice point (target f011). Added on December 3, 2026.** (E7 is reserved for the rank-4 search.)
  - *Statements, read on rendered pages.*
    - A. Stapledon, "Equivariant Ehrhart theory", arXiv:1003.5875v3. Page 2 gives the definition: "Σ_{m≥0} χ_{mP} t^m = φ[t] / ((1 − t) det[I − ρt]) in R(G)[[t]]".
    - Page 37 gives the conjecture: "Conjecture 12.4. If φ[t] is a polynomial and h*_i > 0, then the trivial representation occurs with non-zero multiplicity in φ_i. It may also be interesting to consider the above conjecture in the special case when P contains a G-fixed lattice point in its interior (in this case, h_i > 0 for 0 ≤ i ≤ d)."
    - The special-case sentence is in this 2011 paper, page 37. `targets/f011/statement-corrected.md` places it on page 37 of arXiv:2311.17273v3, which is wrong; I did not edit that file.
    - Two later restatements are stronger in their hypotheses. Stapledon's own (arXiv:2311.17273v3, Conjecture 1.3) asks for the coefficient to be "nonzero and effective". Clarke–Kölbl (arXiv:2412.06524v2, Conjecture 1.5) assume H*(P; G)[t] "is an effective polynomial".
  - *The construction, checked by hand.*
    - P = conv((E, 0) ∪ (0, Q)) in M = N ⊕ K, with E = [−1, 1]³, N = {x ≡ y ≡ z mod 2}, K = Z³²/Zw and w = (1³⁰, 2, 8). Q is the simplex on the images of the 32 basis vectors.
    - The cube vertices lie in N and the q_j lie in K, so P is a lattice polytope in M of dimension 3 + 31 = 34.
    - σ negates x. It is linear on M, preserves N, E and Q, and fixes the origin, which is interior because both summands contain 0 in their interiors (w > 0).
  - *Computation* (runner, `drive.py search`).
    - h*_Q was computed two ways: by box points, and by counting lattice points of kQ through minimal representatives c = a + t*w, with an exact Ehrhart series and no box formula. Both give the same 33 coefficients, summing to 40 = Σw, with h*_Q(−1) = 0.
    - The cube counts (m + 1)³ + m³ (all points) and (2⌊m/2⌋ + 1)² (σ-fixed points) were confirmed by brute force for m ≤ 5.
    - For the free sum, a lattice point (u, v) lies in mP exactly when gauge_E(u) + gauge_Q(v) ≤ m, and gauge_E = max|u_i| is an integer on N. This gives Σ_m L(mP)(g) tᵐ = (1 − t)·S_E(g)·S_Q, which was checked against brute-force enumeration on a small analogue (the cube plus the simplex with w = (1, 1, 2)) for m ≤ 3.
    - Hence φ[t](1) = h*_E·h*_Q, with h*_E = 1 + 5t + 5t² + t³. Also φ[t](σ) = (1 + 6t² + t⁴)·h*_Q/(1 + t), using det(I − σt) = (1 + t)(1 − t)³³ on M.
    - Both are polynomials of degree 34. The power series vanish from degree 35 to 99. Polynomiality holds exactly because h*_Q(−1) = 0, since P^σ is not a lattice polytope.
    - φ₁₃(1) = h*₁₃ = 17 and φ₁₃(σ) = −17, so φ₁₃ is 17 copies of the sign character with trivial multiplicity 0. The same happens in degree 21, by symmetry.
    - φ[t] is not effective: in degrees 11, 15, 19 and 23 the trivial multiplicity is negative (−1, −4, −4, −1), and in degrees 8, 10, 12, 14, 16, 18, 20, 22, 24 and 26 the sign multiplicity is negative. This is consistent, because polynomiality and effectiveness are separate conditions.
  - *Smaller examples.* A search over the same construction (cube ⊕ Q(w)) over every weight vector with Σw ≤ 40 finds the smallest dimension 17, for instance w = (6, 1¹⁴), with a zero trivial multiplicity in degree 10 where φ₁₀ is effective. The search used the box formula only, which agreed with the independent count on the claimed w. Weight vectors with Σw > 40 and other constructions were not searched. The claimed dimension 34 is far from minimal; the construction is engineered, but correct.
  - *Prior work.*
    - Stapledon's Example 4.35 (arXiv:2311.17273v3), its rewording in Clarke (arXiv:2610.17988, §5), and Clarke–Kölbl's hypersimplices (arXiv:2412.06524, Example 1.6) all have effective φ[t] and no interior lattice point.
    - Elia–Kim–Supina (arXiv:2205.05900) note an example that "supports [Sta11, Conjecture 12.4]".
    - Clarke–Higashitani–Kölbl (arXiv:2209.00755, order-two symmetries), Uchiumi (arXiv:2610.41529), Davis–De Loera–Garber et al. (arXiv:2511.10373) and D'Alì–Delucchi (arXiv:2312.14088) do not discuss Conjecture 12.4 or the special case.
    - The arXiv search for "equivariant Ehrhart" found no paper by Chalmers or Ziegler–Chalmers.
    - No paper found addresses the fixed-interior-point special case.
  - *Verdict: HOLDS, for the conjecture as written.* It refutes Conjecture 12.4 in Stapledon's fixed-interior-point special case, in the original 2011 wording (φ[t] polynomial, h*₁₃ > 0). It also refutes the special case of his 2023 restatement, since φ₁₃ is nonzero and effective. It does not refute Clarke–Kölbl's version, which assumes the whole φ[t] is effective.
- **E9. f001-r1: Makhlin's monomial positivity of P_λ(x₁,…,xₙ; −t), MathOverflow 190646 revision 4 (target f001; relation to `results/hall-littlewood-schur-positivity`). Added on December 3, 2026.**
  - *The claim.* Take n = 12, λ = 2ρ₁₂ = (22, 20, …, 2, 0), and the coefficient of (x₁⋯x₁₂)¹¹t³⁰ in P_λ(x₁, …, x₁₂; −t). Every gap is 2, as revision 4 requires, and there are exactly 12 variables. The claimed value is −18,757,452,859,977,172,637,621,779.
  - *Recomputation.* All computation ran on the runner (`drive.py`). I used two different branching formulas from Macdonald III (5.11′), each implemented in Python with exact integers and again in C (compiled on the runner with gcc).
    - The ψ-form expands P directly: factors (1 − t^{m_j(ν)}) where m_j(ν) = m_j(μ) + 1.
    - The φ-form expands Q: factors (1 − t^{m_i(μ)}) where m_i(μ) = m_i(ν) + 1, with Q_(a)(x₁) = (1 − t)x₁ᵃ. It is then divided by b_λ = (1 − t)ⁿ⁻¹.
  - *Validation chain.*
    1. Against the defining sum. Brute-force symmetrisation with sympy, Σ_σ σ(x^λ Π(x_i − t x_j)/(x_i − x_j)), was compared with both branchings at every partition weight for λ = (4,2,0), (6,4,2,0), (5,2,0), (6,3,1,0), (5,3,1,0); all agree. For λ = (2,2,0,0) they differ exactly by Macdonald's normalisation v_λ = (1 + t)².
    2. Stanley's P_(2,2) from the thread: 1 + t on m_(2,1,1) and 2 + 3t − t³ on m_(1,1,1,1).
    3. A Schur route at n = 6. The tournament antisymmetrisation of the merged check (which reproduces t⁸ + 2t⁹ + 3t¹⁰ − t¹¹ on s_(6,6,6,4,4,4)), times Kostka numbers, equals the branching at all 338 partition weights.
    4. The ψ- and φ-forms agree for every n ≤ 11 at the weight ((n−1)ⁿ). The fast versions (numpy and C, modulo six primes with CRT, plus one prime as a check) reproduce the exact n = 9 and n = 11 polynomials.
  - *Result at n = 12, from the C code, ψ-form and φ-form agreeing.* Coefficients t⁰ to t³⁰ were computed; degrees 31 to 66 were not.
    - t⁰ = K_{2ρ,(11¹²)} = 32,834,193,098,697,741,359,313.
    - t²⁹ = 374,788,676,306,364,574,513,742,376.
    - t³⁰ = −18,757,452,859,977,172,637,621,779.
    - This is the only negative coefficient among t⁰ to t³⁰, and it matches the claim digit for digit, together with the claimed t²⁹.
    - The run's DP visited 25,653, 198,391, 176,185, … states at levels 11, 10, 9, …, with 4.0 × 10⁸ transitions in all.
  - *Smallest case in this family.*
    - For λ = 2ρₙ at the weight ((n−1)ⁿ), the whole polynomial in t has no negative coefficient for n ≤ 11 (all degrees, both forms).
    - For λ = 2ρₙ at every partition weight, n ≤ 7, no negative coefficient was found.
    - So n = 12 is the first n in this family at this weight, and t³⁰ is its first negative t-power below 31.
    - Other λ satisfying the gap condition, and other weights for 8 ≤ n ≤ 11, were not searched.
  - *Geometric reading.* By the Weyl character formula, P_{2ρ}(x; −t) = Σ_w w(e^{2ρ} Π_{α>0}(1 + t e^{−α})/(1 − e^{−α})), and its t^k coefficient is the G-equivariant Euler characteristic of a homogeneous bundle on SL₁₂/B. The endpoints match t⁰ ↔ L_{2ρ} = Λ^{66}T and t^{66} ↔ O = Λ⁰T, so t^k ↔ χ(SL₁₂/B, Λ^{66−k}T_{G/B}). I checked only these endpoints of the identification.
    - On that reading, the zero-weight multiplicity of χ(Λ³⁶T) is negative, so some odd cohomology H^{odd}(SL₁₂/B, Λ³⁶T) is nonzero.
    - Higher cohomology of polyvector fields on G/B is known to occur: Jeralds (PAMS 153 (2025), arXiv:2404.10266) gives type D₄, H¹(G/B, Λ³T) = V(ϖ₂), in Example 4.9(b) on the rendered page 10. His Proposition 4.6 shows the total Σ_i(−1)ⁱH^i(Λ^•T) = V(ρ) ⊗ V(ρ) is an honest module (the t = 1 specialisation, P_λ(x; −1)).
    - Belmans (arXiv:2506.09811, §1) points to [Negron–Schedler, Remark 2.2] and [Jeralds, Example 4.9(b)] for full flag varieties. I did not read Negron–Schedler's remark. No source found reports a negative weight multiplicity of a graded piece in type A.
  - *Prior work on the conjecture.*
    - The MathOverflow thread (all 12 comments and both answers) contains no refutation of revision 4.
    - lefttosolve lists `mo-190646` as open. Its agent brief of December 3, 2026 shows only the formalisation, open-math-agents pull request #122846 (merged December 1, 2026). The Lean target there is that every coefficient of P with P · vandermonde = antisym is nonnegative, which this witness would refute. I could not fetch the Lean file itself: GitHub rate limit.
    - Alexandersson's symmetric functions catalogue lists the "MathOverflow conjecture" with no resolution.
    - Bhattacharya–Dai–Hou–Tong (arXiv:2610.41155, §1.3, rendered pages 3–4) only cite it. Their results (Theorems 1.3 and 1.4) concern their own Conjecture 1.2 on b_{λ,µ}(t + 1, t), not Makhlin's.
    - Four further arXiv papers from a web search for the post (2407.14652, 2610.35708, 2605.20954, 2610.16756) do not mention it, and GitHub searches for "mo-190646" and "Makhlin Hall-Littlewood" found only the formalisation pull request.
  - *Verdict: HOLDS.* The witness refutes Makhlin's own monomial statement in exactly n = 12 variables. It is stronger news than the merged result: `results/hall-littlewood-schur-positivity` refutes only Stanley's Schur-positivity strengthening (n = 6), and its README states that Makhlin's question is not refuted. This witness would let that folder, or a new one, settle `mo-190646`.
  - *Caveats.*
    - All recomputations use Macdonald's branching rules: two different forms, several implementations. Agreement with the defining sum was checked directly only up to n = 4, and through the Schur route at n = 6. A third method at n = 12 itself (Schur–Kostka over all µ, or the Euler characteristic) was not run, and the claimed coefficient has not been checked in Lean.
- **E10. c0121-r3: another A₇ witness against Chen's Conjecture 5.11 and Question 8.2 (`results/chen-cluster-monomial-log-concavity`). Added on December 3, 2026.**
  - *Claim.* The run uses M = p₁₈¹⁹p₃₆ in the seed (a, b, c, d, e, f, h) = (p₀₂, p₂₄, p₀₄, p₅₇, p₇₉, p₅₉, p₀₅), varying h with the other exponents fixed at (−10, 6, −7, 2, −19, 6). The claimed slice is 157,966,380·h⁻¹⁰(120 + 116h + 119h²). The good seed is {13, 16, 17, 18, 19, 35, 36}.
  - *Recomputed.* This is the c0121-r2 monomial and seed with the variables reordered (h is c0121-r2's z = p₀₅). The runner recheck of c0121-r2 (the c0121-r2 section above, `drive.py search`) listed exactly this slice among the three non-unimodal ones: (−10, 6, −7, 2, −19, 6) with values 18,955,965,600, 18,324,100,080 and 18,797,999,220. These equal 157,966,380·(120, 116, 119), and 116² = 13,456 < 14,280 = 120·119.
  - The good seed {13, 16, 17, 18, 19, 35, 36} is pairwise noncrossing and contains 18 and 36, so M is a single monomial there, as in c0121-r2's comparison seed {13, 36, 68, 18, 16, 35, 08}.
  - *What it adds.* Nothing. It has the same monomial, exponents and bad seed, the same direction (the p₀₅ coordinate) and the same mechanism, and its dip (120, 116, 119) is shallower than the merged one (27, 26, 27). The only difference is another trivially good seed containing both factors.
  - *Verdict: HOLDS (redundant).*
- **E11. c0121-r4: a third A₇ witness against Chen's Conjecture 5.11 and Question 8.2 (`results/chen-cluster-monomial-log-concavity`). Added on December 3, 2026.**
  - *Claim.* The run uses M = p₂₉·p₃₇·p₀₂²⁸·p₇₉⁴. Its good seed U = (29, 37, 02, 79, 27, 35, 36) contains all four factors. Its bad seed is T = (05, 14, 15, 24, 08, 68, 58), and the slice varies p₀₅ with the exponents of (14, 15, 24, 08, 68, 58) fixed at (−19, −10, 18, 0, −5, −4).
  - *Recomputed* (runner, `drive.py search`, the c0120/c0121 Ptolemy code).
    - T and U are triangulations, and T is not a fan. All 210 Ptolemy relations hold. M has 154,660 terms in T.
    - The slice is 171,291,120, 169,344,630, 172,986,450 at p₀₅⁸, p₀₅⁹, p₀₅¹⁰, that is 62,790·(2728, 2697, 2755). Its log-concavity test gives −953,439,055,487,100, so it falls and then rises and is not unimodal.
    - In T, M has exactly one non-unimodal slice (this one, in the p₀₅ direction) and 23 log-concavity violations. In U it is a single monomial.
  - *What it adds.* A different monomial (four compatible factors instead of two) and a different non-fan bad seed. It is not new in substance: the mechanism is the same as c0121-r2, a dip along the p₀₅ coordinate of a non-fan seed against a seed containing the factors, and nothing is smaller (degree 34 and top exponent 28, against degree 20 and top exponent 19 for p₃₆·p₁₈¹⁹, or degree 15 for p₂₉p₃₇¹⁴). It neither refutes nor sharpens anything beyond the merged results.
  - *Verdict: HOLDS (redundant in substance).*
- **E12. c0121-r5: seed dependence of log-concavity in type A₉ (`results/chen-cluster-monomial-log-concavity`). Added on December 3, 2026.**
  - *Claim.* The run works on the 12-gon (type A₉) with M = p₀₅¹⁴p₁₄p₅₇²p₇₉.
    - In the comparison seed (05, 14, 57, 79, 04, 07, 09, 0 10, 13), M is a single monomial.
    - In the test seed (02, 26, 35, 36, 68, 69, 6 10, 6 11, 06), the row at (7, −8, 6, q, −1, 0, −1, −1, 6) is 102,960, 25,740, 6,864, which is 1716·(60, 15, 4). Since 15² = 225 < 240 = 60·4, it fails log-concavity.
    - The row is decreasing, hence unimodal. The run says so itself, and claims only seed dependence of log-concavity.
  - *Not recomputed.* It is not genuinely new, so only the arithmetic of the reduced row was checked by hand.
  - *What it adds.* Nothing over the merged results. Seed dependence of log-concavity, and the failure of Chen's Conjecture 5.11(1)/Conjecture 1.1(1) for log-concavity, are already shown in the smaller rank A₇: by c0120-r1 (a decreasing row 189,189, 93,522, 48,048, failing log-concavity in a non-fan seed, while M is log-concave in fan seeds by Theorem 1.3) and by p₃₆·p₁₈¹⁹, which fails both properties.
    - The mechanism is the same: one high power times compatible factors, in a seed not containing them, with a decreasing row that is not log-concave. The rank is larger (A₉ against A₇), and the total degree (18) is between ours (15 and 20).
    - Below A₇, E6 records a log-concavity failure in A₅. Nothing in this run is smaller or covers a new direction or seed type.
  - *Verdict: HOLDS (redundant).*

- **c0330-r1 (Zhang–You–Zhao conjecture on sat(n, K_s ∨ P_k), cited as Conjecture 1.1 of arXiv:2610.34990v1). Checked by hand on December 3, 2026.** The audit's diagnosis is confirmed on the rendered pages. The citing paper (page 1) and the original preprint (arXiv:2511.20213v1, abstract, page 1) both define H-saturated with "for any edge e ∈ E(Ḡ)", the missing edges. The bar was lost in the text layer, so our extracted statement printed E(G). The run's witnesses, the edgeless graphs on 6 and 3 vertices for K₃ ∨ P₃ and P₃, are saturated only under that misprint. Adding any missing edge gives a graph with one edge, which contains neither target, so neither host is saturated. By hand at k = s = 3 and n = 6: K₃ ∨ P₃ is K₆ minus an edge, so a 6-vertex graph is K₃ ∨ P₃-saturated exactly when it has 13 edges, and sat(3, P₃) = 1 (one edge plus an isolated vertex). Both sides equal 13 = 3 + 9 + 1, as the citing paper's Theorem 1.2 (s = 3, proved) also gives. The run also targeted s = 3, which that theorem settles. Verdict: FAILS (statement misprint from the text layer; not a counterexample). `targets/c0330/statement-corrected.md` now restores E(Ḡ), quotes Conjecture 5.2 of the preprint (page 25), and restricts the open target to s ≥ 4.

**Correction, December 3, 2026 (E1 and the merged normal-complexes result).** A later prior-work search found Brent Holmes, *Lower bounds for the diameter of the dual graph of a normal complex*, Electronic Journal of Combinatorics 25(1) P1.60 (2018), arXiv:1611.07354. Its Figure 4 is the merged 7-vertex witness up to relabelling, already published as a normal complex beyond the Hirsch bound; Holmes does not compute flag deficiency, so only "fd = 1" (and with it the answer to Benedetti–Menara Question 9.3 as printed) is new. His Theorem 5.3 already exceeds 1.05n, with ratio tending to 5/4, so E1 is not new either. The earlier "nothing found" verdicts above were wrong; the folder is relabelled "Partly known".
