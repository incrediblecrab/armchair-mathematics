# Leak audit: Abhyankar–Sathaye packet

## Findings

### 1. The threshold `n ≥ 4` — strong leak

It appears as "for every integer $n \ge 4$" in STATEMENT and as `∀ n : ℕ, 4 ≤ n → …` in FORMAL `Problem.P`.

A neutral statement of this classical question would range over all $n$, or start at $n \ge 3$, where the open range begins ($n = 2$ is Abhyankar–Moh–Suzuki). Cutting off at 4 and excluding exactly the case $n = 3$ is unnatural, and an informed solver can read several things from it:

- **The question was settled, and recently.** The cutoff only makes sense if something new is known from $n = 4$ on but not at $n = 3$. Strong.
- **The answer is negative.** A counterexample built in a fixed dimension survives adding variables ($F \in R[z_5,\dots,z_n]$), so a negative result naturally takes the form "every $n \ge d$". Experts also know that the famous candidate noncoordinates with zero fibre $\mathbb{C}^3$, the Vénéreau-type polynomials, live in $\mathbb{C}^{[4]}$. "$n \ge 4$, but not 3" therefore points at a dimension-4 counterexample. Moderate to strong.
- **The size of the witness.** The minimal dimension of the construction is 4 ($R = \mathbb{C}[h,u,v,w]$), and the threshold gives this away directly. Moderate.

The ANSWER NOTES already flag this under "Doubtful points". Restricting $P$ to $n = 4$ alone would carry the same hint.

### 2. "For $n \ge 1$ let …" followed by "for every integer $n \ge 4$" — minor amplifier

The definitions are set up for all $n \ge 1$, and then the proposition jumps to 4. The contrast draws attention to the cutoff. This is weak on its own and disappears with the fix for finding 1.

### 3. Checked and judged neutral

- **Field $\mathbb{C}$.** This is the standard characteristic-0 setting.
- **Definition of coordinate.** It is given via automorphisms, plus the "component of a polynomial automorphism" gloss. Both are standard. There is no mention of gradient, Jacobian, critical points, fibres, locally nilpotent derivations, or the Shpilrain–Yu obstruction.
- **Hypothesis wording.** "the quotient … is isomorphic, as a $\mathbb{C}$-algebra, to $\mathbb{C}[t_1,\dots,t_{n-1}]$" is the standard algebraic phrasing.
- **Lean names.** `IsCoordinate`, `QuotientIsPolynomialRing`, `P`, `answer_P`, `answer_notP` are neutral. `answer_P` comes first, which is the conventional order.
- **"Decide whether $P$ holds: prove $P$ or prove not-$P$."** This is symmetric.
- **Background, attribution, dates.** None are given, and the conjecture is not named. Leaving out the name is fine, since experts recognize it anyway.
- **`Fin (n - 1)` truncated subtraction.** This is harmless for $n \ge 1$.
- **Expressions copied verbatim from the official file** (`Ideal.span {F}`, `≃ₐ[ℂ]`). The solver cannot see the source, so these reveal nothing.

### 4. Inherent residual (cannot be fully removed)

With the cutoff removed, proving $P$ would require settling $n = 3$, the notorious hard case. Proving ¬$P$ needs only one witness in some dimension. A solver may still guess that ¬$P$ is the intended side. This asymmetry comes from the "settled question" framing itself, not from the packet, and it is much weaker than the explicit cutoff.

## VERDICT: leaky

## Minimal edits

1. **FORMAL:** in `def P`, replace `4 ≤ n` with `1 ≤ n`.
   - Do not drop the bound altogether. At $n = 0$, $F = 0$ gives $\mathbb{C}/(0) \cong$ `MvPolynomial (Fin 0) ℂ`, but `Fin 0` is empty, so `IsCoordinate` fails and $P$ becomes trivially false.
   - At $n = 1$, $P$ holds, since the quotient being $\mathbb{C}$ forces $\deg F = 1$.
2. **STATEMENT:** replace "for every integer $n \ge 4$" with "for every integer $n \ge 1$". The opening "For $n \ge 1$ …" then matches, which also removes finding 2.

These edits preserve fidelity. Widening the range of $n$ only strengthens $P$, so ¬$P$ still follows at once from the official theorem at $n = 4$:

```
⟨F, hq, hnc⟩ := exists_noncoordinate_polynomial 4 le_rfl
hnc (h 4 (by norm_num) F hq)
```

Update the ANSWER NOTES accordingly. The "restricted to the dimensions the official result covers" sentence and the derivation using `le_rfl` both need to change to the `(by norm_num)` form.

If you prefer a classical-looking range, `3 ≤ n` (the open range) is an acceptable alternative, but `1 ≤ n` singles out no dimension at all.
