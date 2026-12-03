# Leak audit: Invariant Subspace Problem packet

## Item-by-item review

**1. "Decide whether $P$ holds: prove $P$ or prove not-$P$." and the ordering `answer_P` before `answer_notP`**
Both sides are offered symmetrically. Putting the positive side first matches how the problem is classically phrased ("does every operator have…?"). It does not signal direction: the answer is ¬P, and nothing emphasises that side. **No leak.**

**2. The fact that the question is posed as decidable at all**
A solver will recognise this as the Invariant Subspace Problem, which is famous as open. Framing it as "settle it" implies it has been settled. That is inherent to the task format and cannot be removed without changing the task. Nothing in the wording adds recency cues: no "recently", "it is now known", dates or attribution. **Unavoidable baseline, not a packet-specific leak.**

**3. "separable and infinite-dimensional", `¬ FiniteDimensional ℂ H`, `SeparableSpace`**
These are exactly the standard hypotheses.
- Non-separable spaces are trivially positive, because the closed span of an orbit is a proper invariant subspace.
- Finite dimension must be excluded either way.

Neither hypothesis points toward a construction. **No leak.**

**4. "for every separable infinite-dimensional complex Hilbert space $H$" (quantifying over all $H$ rather than fixing ℓ²)**
The notes say `OnL2` and `HilbertSpaceForm` were deliberately dropped because they name ℓ² and the direction. That removal is correct and complete: no trace of ℓ², sequence spaces, bases, shifts or weights remains in either file. Quantifying over all such $H$ is equivalent and is the neutral textbook form. **No leak.**

**5. Opening paragraph "Let $H$ be … and let $T : H \to H$ be a bounded linear operator", then $P$ re-quantifies over $H$ and $T$**
This is slightly redundant, since a fixed $H$ and $T$ are introduced but never used. In principle a fixed-space framing could echo the omitted "on a specific Hilbert space" form, but here it reads as ordinary definitional set-up for "invariant" and "nontrivial". At most a very faint signal. **Negligible.**

**6. Invariance as `∀ x ∈ M, T x ∈ M`, closedness as `IsClosed (M : Set H)`, `M ≠ ⊥ ∧ M ≠ ⊤`**
These are plain, elementary encodings. No unusual Mathlib API (such as `invtSubmodule` or `ClosedSubmodule`) hints at a source library or a particular development. **No leak.**

**7. Declaration and namespace names `Problem`, `P`, `answer_P`, `answer_notP`**
They are generic. Nothing echoes `ISP`, `not_ISP`, `isp-hilbert-spaces` or any author or repository. **No leak.**

**8. Choice of setting (complex Hilbert space rather than Banach space)**
This is the classical open case. Banach-space counterexamples (Enflo, Read) are old background and are not mentioned. Nothing hints at the method, witness or constants. **No leak.**

**9. `H : Type` (universe 0), `import Mathlib`, toolchain**
These are neutral. The version notes are not visible to the solver. **No leak.**

## Verdict

VERDICT: not-leaky

## Minimal edits

None are required. As optional polish, you could remove the faint redundancy in item 5 by deleting the fixed "$H$ … and let $T$ …" clause and defining "invariant" and "nontrivial" directly for an arbitrary $H$ and $T$. For example:

> For a Hilbert space $H$ and a bounded linear operator $T$ on $H$, a closed linear subspace $M \subseteq H$ is *invariant* under $T$ if $T(M) \subseteq M$, and *nontrivial* if $M \neq \{0\}$ and $M \neq H$.
