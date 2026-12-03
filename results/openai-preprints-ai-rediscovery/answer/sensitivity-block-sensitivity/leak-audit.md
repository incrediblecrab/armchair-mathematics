# Leak audit: sensitivity vs. block sensitivity packet

## Findings

**1. Background line.** "Nisan and Szegedy (1994) asked whether block sensitivity is at most quadratic in sensitivity."
- This is a neutral, accurate historical framing. "Asked whether" does not lean either way, and nothing indicates recency or that the question was settled.
- It leaves out both Huang (2019, bs ≤ s⁴) and the known separations (Rubinstein, Virza, Ambainis–Sun). Leaving out both sides together is balanced. Including only one side would have skewed the framing.
- **Strength: none.**
- Side note: the ANSWER NOTES say this line "still says … bs(f) ≤ s(f)²". It does not. It already says "at most quadratic", which matches the new P. This is a bookkeeping inconsistency in the notes, not a leak, but the notes should be corrected.

**2. Form of P.** "there is a real constant C such that … bs(f) ≤ C s(f)²", with the inequality in ℝ.
- This is the standard O(·) form of the open question. The solver cannot see the earlier constant-1 version. The real-valued C and the casts are ordinary formalization choices.
- **Strength: none.**

**3. Order of sides.** `answer_P` comes before `answer_notP`, and the statement says "prove P or prove not-P".
- This is the default template order and carries no information.
- **Strength: none.**

**4. Generality of the definitions.** The definitions are written for `{I : Type} [Fintype I]`, while P only uses `Fin n`.
- This is mildly unusual for a self-contained packet. It is an artifact of the upstream development, where structured index types (children per row and position, composition over products) are natural.
- A very attentive solver might read it as a sign that the definitions came from a construction or composition development. Generic `Fintype` definitions are also common Lean style, though.
- **Strength: negligible to very weak.**

**5. Per-definition `noncomputable` and `open scoped Classical`.**
- These are routine and reveal nothing.
- **Strength: none.**

**6. Omitted material.**
- The packet contains no trace of the witness-side conditions (f(0) = 0, nonconstancy, 0 < n), the rate 2^d/(4(d+2)²), joint sensitivity, tournaments, nested predicates, "at zero" phrasing, `Paper320` or OAI names, or any date or author.
- The declaration names (`flip`, `sensitivityAt`, `blockSensitivityAt`, `P`, `answer_P`, `answer_notP`) are neutral.
- **Strength: none.**

**7. Who settled it.**
- There is no attribution, date, or venue anywhere in the visible files.
- **Strength: none.**

## Outside the packet, but worth flagging

The notes plan to compile the new P and the `answer_notP` derivation "on the public Actions sandbox". A public CI run that contains a proof of `¬ P` (or even a file named `answer_notP` with a real proof body) would publish the answer direction. That output can then be indexed and end up in future training data. I recommend compiling privately instead.

## Verdict

VERDICT: not-leaky

## Minimal edits

- **Optional, to remove the only faint signal (item 4):** specialize the definitions to `Fin n`. For example, replace `{I : Type} [Fintype I]` with `{n : ℕ}` and `I` with `Fin n` throughout. Alternatively, keep them as they are; the signal is negligible.
- **Notes only (not visible to the solver):** fix the sentence claiming the background line says "bs(f) ≤ s(f)²".
