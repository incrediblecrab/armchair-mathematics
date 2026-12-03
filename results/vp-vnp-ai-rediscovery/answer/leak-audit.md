# Leak audit: VP vs VNP packet

## What the solver sees, checked against each leak category

**(1) Signs the question is settled or was recently worked on.** The text has no "recently," "it is now known," "show that," dates, or version and commit hashes. The docstrings are stripped, and no Mathlib commit or toolchain string appears.

- *"Decide whether $P$ holds: prove $P$ or prove not-$P$."*
- The pair `answer_P` / `answer_notP`.

These do imply that a definite answer exists. That comes from the packet template, though, and is the same for every problem, so it doesn't count as a leak specific to this problem.

**(2) Direction of the answer.**

- **Ordering.** *"prove $P$ or prove not-$P$"* and `theorem answer_P` come before `answer_notP`. If the template always puts $P$ first, this carries no information. If it ever varies, putting the true side first is a weak hint. Risk is very low, provided the template is fixed.
- **Quantifier.** *"for every field $F$, VP$(F)$ is a proper subset of VNP$(F)$"* uses a uniform ∀F. A setter holding a negative result over one particular field might have framed it differently, so this could faintly suggest a uniform, characteristic-free positive result. However, "Valiant's hypothesis over every field" is a standard way to state the conjecture, and it is exactly the official `Separation`. Risk is negligible.
- **"proper subset."** The inclusion VP ⊆ VNP is trivial (take $r = 0$), so "proper subset" just means VP ≠ VNP. This is the neutral, classical phrasing.

**(3) Method, construction, witness, constants, or shape of the answer.**

- The permanent, the Hamiltonian cycle polynomial, `MainTheorem` / `MainTheoremApprox`, and the bound $m^{c(\log_2 m)^{1/3}}$ are all absent. Nothing in the definitions points to a particular hard polynomial or lower-bound technique.
- **Definitions.** `Computes` (gate list, with variables and constants counted as gates), the VP bounds $n^a + a$ on variables, degree and size, and VNP as Boolean-cube sums of a VP family are all textbook p-family definitions.
- **Omitted definitions.** Omitting border classes (`VPBar`, `Approximates`, `SeparationClosure`) is neutral, because the classical statement never mentions them.
- **`CommSemiring` generality** in `VP` and `VNP`, with `Field` imposed only in `P`, is the official style and hints at nothing.

**(4) Who settled it.** There are no names, repo paths (`anthropics/formal-math`), or attribution in either file.

**Fidelity side-check.** The STATEMENT matches the FORMAL:

- The universe-0 restriction is invisible in the prose, and universes are no longer mentioned.
- The `aeval` / `Bool → 1/0` substitution matches the "$g_n(x, e)$ for $e \in \{0,1\}^{r(n)}$" wording.

## VERDICT: not-leaky

**Edits:** none required. Optional hardening, only if the template does not already do this:

1. Keep the order "prove $P$ or prove not-$P$" and `answer_P` before `answer_notP` fixed across all packets, or randomise it per packet. Never let it depend on the true answer.
