import QuandleRingIdempotent.Statement
import QuandleRingIdempotent.Data
import QuandleRingIdempotent.Witness
import QuandleRingIdempotent.Audit

/-!
# Conjecture 6.2 of Elhamdadi, Nunez and Singh (arXiv:2207.09257v1)

Root module. `QuandleRingIdempotent/Statement.lean` states the conjecture twice: over Mathlib's
`Quandle`, and with the paper's own quandle axioms. `QuandleRingIdempotent/Data.lean` holds the
tables for A₅ and checks them in the kernel. `QuandleRingIdempotent/Witness.lean` proves that the
element u of ℤ[Conj(A₅)] is a nonzero idempotent of augmentation 0, and so refutes both
statements. `QuandleRingIdempotent/Audit.lean` fails the build if any main theorem depends on
`sorryAx` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/
