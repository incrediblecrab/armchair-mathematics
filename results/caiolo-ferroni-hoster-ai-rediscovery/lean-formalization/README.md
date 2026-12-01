# Lean formalization of the Caiolo–Ferroni–Hoster counterexample

A machine-checked disproof of Conjecture 7.3 of Caiolo, Ferroni and Hoster ([arXiv:2605.28474](https://arxiv.org/abs/2605.28474)): for every matroid, the dual Chow polynomial of its lattice of flats has only nonpositive real zeros. This is a human-guided track (track B), separate from the AI-alone experiment: its formalizers were given the human disproof's write-up and verifier from [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/caiolo-ferroni-hoster), not that repository's Lean, so it is an independent check of the published counterexample family. The same family is the one the autonomous pipeline rebuilt in [v2-r13](../../autonomous-disproof/targets/caiolo-ferroni-hoster-v2-r13/).

## The theorem

[`../lean/CaioloFerroniHoster.lean`](../lean/CaioloFerroniHoster.lean) proves

```lean
theorem caiolo_ferroni_hoster_7_3_false :
    ∃ M : Matroid ((GaloisField 17 4 × GaloisField 17 4) ⊕ GaloisField 17 4),
      M.E = Set.univ ∧ M.E.Finite ∧ matroidRank M M.E = 5 ∧ (∀ B, M.IsBase B → B.ncard = 5) ∧
      ∃ z : ℂ, z.im ≠ 0 ∧
        (Incidence.paperDualChow (fun U : Flats M => matroidRank M U.val) (bottomFlat M) (topFlat M)).eval₂ (Int.castRingHom ℂ) z = 0
```

that is: there is a rank-five matroid (Mathlib's `Matroid`, the q = 17 member of the published family) whose dual Chow polynomial, defined as in the paper from the incidence algebra of its lattice of flats (`Incidence.paperDualChow`), has a complex root that is not real. It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` and no `native_decide`. CI builds it on every push through [`lean/`](../../../lean/lakefile.toml) on Lean v4.33.1 and Mathlib 0df444a360ea, and [`lean.yml`](../../../.github/workflows/lean.yml) fails if its axioms change or any declaration uses `sorry`.

## How it was built

GPT-6.2 Astra formalizers, each a separate call, wrote Lean files and compiled them on [`lean-sandbox.yml`](../../../.github/workflows/lean-sandbox.yml) (networking off), revising from the compiler output ([`harness/formalize.py`](harness/formalize.py), [`harness/integrate.py`](harness/integrate.py)). A file was accepted only if it compiled with no `sorry`, only the three axioms, and the required theorem name; a person then read each accepted statement. Stages, with every attempt and compiler output in [`runs/`](runs/):

| Stage | Result |
|---|---|
| s1 certificate | the two q = 17 discriminants from the published closed forms (8 files) |
| s2 definitions | flag counts and the dual Chow machinery for graded posets (5 files) |
| s3, s4 family | the family's flats, the family as a Mathlib `Matroid` for every prime power (`family_is_matroid`), its flag counts, and the q = 17 discriminant from actual flag counts (`dualChow_counterexample_q17`) |
| s5 one file | a rank-five Mathlib matroid whose dual Chow polynomial is the gamma expansion of a quadratic with negative discriminant (6 files) |
| s6 gaps | the computed polynomial equals the paper's incidence-algebra definition for every finite bounded ranked poset (`dualChow_eq_paper_def`, 6 files); a negative gamma discriminant gives a non-real root (`conjecture_7_3_false`, 6 files, 2 over Mathlib's `Matroid`) |
| s7 final | `caiolo_ferroni_hoster_7_3_false`, above ([runs/s7-final-a3](runs/s7-final-a3/ACCEPTED.lean)) |

## What the audits say

Two independent audits compared the definitions with the paper. The [first](runs/definition-audit.md) found the computed invariant faithful and named the gaps that s5 to s7 then closed. The [second](runs/definition-audit-2.md) found the formalized "paper definitions" faithful for the bounded characteristic dual Chow polynomial, which is the matroid case used here, but narrower than the paper's general definitions: finite posets with one rank function, specialised to the characteristic kernel, and a division fallback that applies only off genuine kernels. None of these narrowings affects the theorem above.

## Limits

The formalizers saw the human disproof's write-up, so this certifies the published counterexample independently; it is not an AI-alone result. The theorem covers q = 17; the published family covers every prime power q ≥ 17. The paper inputs are fetched, never committed (`inputs/` is git-ignored).
