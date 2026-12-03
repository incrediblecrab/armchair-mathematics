# Leak audit: average sensitivity of degree‑d PTFs (Gotsman–Linial, asymptotic form)

## Summary

The packet is close to clean. It has no attribution, no year, no "open/recent" language, no mention of the exact extremal form or the refuting examples, and no hint of the parity trick, the weighted Fourier grading, or the coupling argument. The constant 8 has been replaced by an existential `C`. The leaks I found are framing tilts toward the "P holds" direction, and all are weak.

## Findings, from most to least significant

1. **"That is, the average sensitivity of degree-$d$ polynomial threshold functions is $O(d\sqrt n)$, with one absolute constant for all $n$ and $d$."**
   - The sentence is meant to restate P, but it is written as a flat declarative claim ("…*is* $O(d\sqrt n)$"). A solver could read it as the author asserting the result. This hints at direction (2).
   - Strength: weak to moderate. It is the only sentence in the packet that reads as a claim rather than a definition.
   - "With one absolute constant for all $n$ and $d$" is a legitimate clarification of the quantifiers. It gives no extra signal beyond the formal `P`.

2. **Ordering: the true side is stated as P, and `theorem answer_P` comes before `theorem answer_notP`.**
   - The positive side is put forward as "the proposition", and its proof slot comes first. If the packet template always does this, the signal is negligible. If templates sometimes put the false side first, this is a weak direction hint (2).
   - Strength: weak.

3. **"…in particular $\operatorname{sgn}(0) = 1$."**
   - This matches rubric step 1, where the perturbation is valid because sgn(0)=1. However, some convention at 0 is needed for $f$ to be $\pm1$-valued, and this one is standard. It does not point to the method.
   - Strength: negligible. No change needed.

4. **Threshold function is real-valued with values ±1; `IsMultilinear`; hypotheses `1 ≤ d ≤ n`.**
   - These are Lean conveniences and harmless quantifier restrictions, and none reveals the method.
   - Real-valued $f$ fits the later multiplication-operator view, but it is the default formalisation choice.
   - Strength: negligible.

5. **Declaration names** (`averageSensitivity`, `polynomialThreshold`, `sensitiveVertices`, `flipAt`, namespace `Problem`).
   - All are neutral and descriptive. Nothing reveals the source module (`GotsmanLinial`, `OAI…`) or the author.

**Not leaks:**
- The shape $C\,d\sqrt n$ is the content of the question itself.
- The solver may recognise the problem as the Gotsman–Linial conjecture. That cannot be avoided, and it signals no resolution: from pre-2026 knowledge it looks open.

## VERDICT: minor

## Minimal edits

1. Replace the sentence in finding 1 with:
   > "Informally, $P$ asserts that the average sensitivity of degree-$d$ polynomial threshold functions is $O(d\sqrt n)$, with one absolute constant for all $n$ and $d$."

   Alternatively, delete the sentence; the formal statement already fixes the quantifiers.
2. Make the ordering neutral. Either confirm that the template always puts `answer_P` first and states the conjecture as P regardless of truth, or list `answer_notP` first in the formal file and change "prove $P$ or prove not-$P$" to "prove $P$ or prove $\neg P$" with no further emphasis. If the template ordering is fixed across all packets, no change is needed.
