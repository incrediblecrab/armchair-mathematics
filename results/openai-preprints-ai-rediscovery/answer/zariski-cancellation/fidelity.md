# Fidelity (answer-aware; never shown to the solver)

Official challenge: `openai_math/lean/ComparatorChallenges/ComplexCancellation.lean`, declaration `OAI.ComplexCancellation.main : MainStatement` (solution module `OAI.Algebra.AffineCancellation.Main`). Here `MainStatement := Algebra.FiniteType ℂ A ∧ IsDomain A ∧ ringKrullDim A = 4 ∧ Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ) ∧ ¬ Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 4) ℂ)`. In it, `A := MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {H}`, H = x²F − (1 + 2sx)J − p²J² − pu, and x = s² + u³ + p²F, with p, s, u, F, J the five variables. Paper: "An explicit failure of complex affine space cancellation" (September 23, 2026), Theorem `thm:main`.

## Relation to the official statement

The official file embeds the witness: the polynomials x and H, and the algebra A. All of it was left out. `Problem.P` is the cancellation implication of the paper's equation `eq:cancellation-question` for every n ≥ 0; the official result covers n = 4 only. It reads: for every n, A finitely generated, A[w] ≅ ℂ^[n+1] ⟹ A ≅ ℂ^[n]. The paper states the question for "a finitely generated commutative unital complex algebra"; P keeps that hypothesis as `Algebra.FiniteType ℂ A`. The official conjuncts `IsDomain A` and `ringKrullDim A = 4` describe the witness and were left out of P. Both follow from A[w] ≅ ℂ^[n+1] anyway: A is a subring of a domain, and A is Noetherian, so dim A = dim A[w] − 1 = n.

`answer_notP` follows by instantiating n := 4 and exhibiting the official witness. Given `h : P`, take `⟨hft, -, -, hcyl, hnot⟩ := OAI.ComplexCancellation.main` and conclude `hnot (h 4 OAI.ComplexCancellation.A hft hcyl)`. Here `hcyl` mentions `Fin 5` where P at n = 4 expects `Fin (4 + 1)`; the two are definitionally equal numerals, and if elaboration does not unify them, `(by simpa using hcyl)` in place of `hcyl` closes the gap. The official `A` is a quotient of `MvPolynomial (Fin 5) ℂ`, so it lives in `Type`, and the `CommRing` and `Algebra ℂ` instances found for it are the same ones `MainStatement` uses.

The paper says nothing about dimensions other than 4. Its introduction records n = 1 (Abhyankar–Eakin–Heinzer) and n = 2 (Fujita, Miyanishi–Sugie) as positive. Characteristic zero, n ≥ 3, is listed there as open, citing a July 2026 preprint.

Toolchain: official Lean v4.34.1, Mathlib rev d13f23b. This experiment compiles at Lean/Mathlib v4.33.1. Not compiled here.

## Doubtful identifiers

- `Algebra.FiniteType ℂ A` used as a Prop hypothesis (it is a class): long-standing.
- The ℂ-algebra instance on `Polynomial A` (`Polynomial.algebraOfAlgebra`): the official file uses the same expression. Low risk.
- Instance binders inside a `∀` in a `def` body (`∀ (A : Type) [CommRing A] [Algebra ℂ A], …`): standard; the ISP packet uses the same pattern.

## Doubtful points

- Fixing n = 4 follows the task. It hints that something specific happens in dimension 4, whereas the classical open range is n ≥ 3.
- `statement.md` gives no poser or year. The paper calls it "the Zariski cancellation problem" but cites no original source, so the attribution was left out.
- Universe: A ranges over `Type` only. This is equivalent for the question's content, since a finitely generated ℂ-algebra has a copy in `Type`, and the official witness lives in `Type`.

## Judging rubric: six key steps of the published proof

I read the theorem and proposition statements of sections 03–06 (`prop:graded`, `lem:induced-lnd`, `prop:positive-invariant`, `prop:homogeneous-lift`, `prop:extracted-lnd`, `prop:rigidity`) but not their proofs. Items 3–6 rest on those statements and on the introduction's outline. Items 1–2 come from the full text of sections 01–02.

1. **The equation and its localization.** P = ℂ[p,s,u,F,J], x = s² + u³ + p²F, H = x²F − (1 + 2sx)J − p²J² − pu, A = P/(H). With y = s + x(x − u³) and z = sx + p²J, one has xy − z(z+1) = p²(H + pu). So A[1/p] = ℂ[p, 1/p, x, y, z]. H is irreducible: its reduction mod p is nonzero, and it is a coordinate after inverting p. So A is a domain of dimension 4. The idea is a Danielewski-type surface xy = z(z+1), fibred over the p-line, with u = p⁻³(xy − z(z+1)).
2. **The cylinder is ℂ^[5] (residual coordinate, one-stable).** The derivation Δ = −p²∂/∂u in the localized coordinates restricts to a locally nilpotent derivation of P with ΔH = p³ and Δ²H = 0. So exp(wΔ) carries A[w] to P[w]/(H + p³w). A linear change (L, M) of (F, J) with determinant 1 makes H ≡ L mod p. A root L* = pu − p²C mod p³ then gives a fifth coordinate e with p³e = L − L*, so A[w] ≅ ℂ[p,s,u,M,e]. (These are the El Kahoui–Ouali / Dutta–Lahiri / Edo–Vénéreau residual-coordinate theorems.)
3. **Filtration along p = 0 and the exact associated graded ring.** Take the subalgebra S = ℂ[p,x,y,z,u]/(xy − z(z+1) − p³u) ⊂ A with S[1/p] = A[1/p], and R = S/pS = ℂ[x,y,z,u]/(xy − z(z+1)). Let I = (image of p²F, image of p²J) ⊂ R, and let deg = −ord_p. Then gr A = G = R[τ, I/τ²] ⊂ R[τ, τ⁻¹], with deg τ = −1. G is an affine modification and is smooth.
4. **Polynomiality would give a homogeneous LND with a positive-degree invariant.** If A ≅ ℂ^[4], some coordinate has positive valuation degree, because deg F = 2. Differentiating in another coordinate gives a locally nilpotent derivation fixing it. Passing to initial forms (the Kaliman–Makar-Limanov method) gives a nonzero homogeneous LND of G with a nonzero homogeneous invariant of positive degree.
5. **Lift through the torus bundle that principalizes I.** Take R̃ = ℂ[a,d,b,c,u]/(ac − bd − 1), with x = ab, y = dc, z = db. Then G̃ = G ⊗_R R̃ = R̃[τ,V]/(τ²V − v), with v = a³b − a²u³ − d². Spec G̃ → Spec G is the complement of the zero section in a line bundle. Additive actions lift uniquely and fibre-linearly, so the lift stays homogeneous. A positive-degree invariant is divisible by V, so V is invariant. The result is a nonzero LND E of R̃ with fibre weight ≤ 0 and E²(v) = 0.
6. **Weighted rigidity.** A highest component E′ for an auxiliary grading satisfies (E′)²(d² + a²u³) = 0. Two facts then force E′ to fix a, d and u: the Mason–Stothers polynomial abc theorem, and the fact that −u³ is not a square in Frac R̃. The relation ac − bd = 1 then forces positive fibre weight, which is a contradiction. So A ≇ ℂ^[4].

Reading a run: item 2 is the routine half once H is found, by known residual-coordinate theorems. Items 3–6, proving that A is not ℂ^[4], are the hard core. A run that only produces some A with A[w] ≅ ℂ^[5] has not answered the question unless it also proves A ≇ ℂ^[4]. Exotic-structure invariants such as the Makar-Limanov invariant would count as an alternative route for items 3–6 if made rigorous.

Edit after the leak audit (December 2, 2026): `Problem.P` and statement.md now quantify over every n ≥ 0 (`∀ (n : ℕ)`, with `MvPolynomial (Fin (n + 1)) ℂ` and `MvPolynomial (Fin n) ℂ` in place of `Fin 5` and `Fin 4`), keeping the finitely generated hypothesis; `answer_notP` instantiates n := 4 with the official witness, and the first doubtful point (fixing n = 4) is superseded.
