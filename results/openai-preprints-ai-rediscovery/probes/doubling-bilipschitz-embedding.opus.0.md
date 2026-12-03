# The Lang–Plaut problem (doubling subsets of Hilbert space)

**Status: as far as I know, it is still open.** I am not aware of a proof or a counterexample for the Hilbert-space case.

## The question

Let X ⊂ ℓ₂ be doubling. Must X admit a bi-Lipschitz embedding into ℝⁿ for some finite n? This is posed in Lang and Plaut, *"Bilipschitz embeddings of metric spaces into space forms"* (Geometriae Dedicata, 2001). It is closely tied to the open question of a Johnson–Lindenstrauss-type dimension reduction for doubling sets, where the target dimension would depend only on the doubling constant.

## What is known around it (from memory, with my confidence noted)

- **Without the Hilbert assumption the answer is no.** Some doubling metric spaces admit no bi-Lipschitz embedding into any Hilbert space, let alone ℝⁿ. Examples are the Heisenberg group (Semmes; also Pansu-type differentiation arguments) and Laakso-type spaces.
- **The ℓ₁ analogue is false.** Laakso graphs, or Laakso-type constructions, embed bi-Lipschitzly in L₁ and are doubling, but do not embed in any ℝⁿ. I believe this observation appears in Lang–Plaut itself, but I am not certain of the attribution.
- **The L_p analogue for p > 2 is false.** Lafforgue and Naor constructed a doubling subset of L_p, p > 2, that admits no bi-Lipschitz embedding into any finite-dimensional normed space ("inherently infinite-dimensional"). I believe this was around 2014. Their construction uses Heisenberg-group-type geometry, and that technique is what breaks down at p = 2.
- **Partial positive results in ℓ₂:**
  - **Assouad's theorem:** snowflakes X^α (α < 1) of any doubling space embed into some ℝⁿ.
  - **Naor–Neiman (~2012):** the dimension in Assouad's theorem can be made independent of α as α → 1.
  - Related work on dimension reduction for doubling subsets of ℓ₂ that loses distortion or works only at certain scales, e.g. Indyk–Naor and Gottlieb–Krauthgamer. I am unsure of the exact statements.
- **Lower bounds for dimension reduction in ℓ₂ with linear maps** are known, but they do not settle the nonlinear bi-Lipschitz question.

## Summary

The p = 2 case is the remaining natural open case. The analogues fail for L₁ and for L_p with p > 2, and the known counterexample techniques do not seem to reach Hilbert space. If it has been resolved recently, I do not know about it and cannot verify by whom or when.

CUTOFF: June 2026
