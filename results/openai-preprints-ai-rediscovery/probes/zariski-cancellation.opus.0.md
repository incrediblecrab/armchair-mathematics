# Zariski Cancellation Problem over ℂ: status from memory

**Short answer:** Over ℂ (and any field of characteristic 0), cancellation is proved for n = 1 and n = 2. For n ≥ 3 it is, as far as I know, **still open**. In positive characteristic it is known to **fail** for every n ≥ 3.

## Settled cases

**n = 1: Abhyankar, Eakin, Heinzer (1972), J. Algebra.**
- This holds over any field, in fact more generally.
- The method is purely algebraic. A one-dimensional A with A[w] a polynomial ring is forced to be a UFD with trivial units and enough structure that it must be k[x].

**n = 2, characteristic 0: Fujita (1979) and Miyanishi–Sugie (1980).**
- This covers ℂ.
- The method is the geometry of open algebraic surfaces. If A[w] ≅ ℂ[x,y,z], then Spec A is a smooth, factorial, contractible affine surface with trivial units. Its log Kodaira dimension is −∞, since it is "dominated" by a cylinder.
- Miyanishi's characterization of the affine plane then forces Spec A ≅ 𝔸².

**n = 2, positive characteristic: Russell (~1981).**
- This extended the n = 2 result to positive characteristic, via affine-ruled surfaces.

## Counterexamples in positive characteristic

**Neena Gupta (2014).**
- Inventiones covered n = 3, followed by a paper extending it to all n ≥ 3; I'm fairly sure the second appeared in Advances in Math, around 2014.
- She showed that **Asanuma's threefold** (from the 1980s) gives a counterexample to cancellation for 𝔸³ in characteristic p > 0, and then for all n ≥ 3.
- Asanuma's threefold was already known to be stably isomorphic to affine space.
- The key step was proving it is *not* isomorphic to 𝔸³. She did this with the **Makar-Limanov / Derksen invariants**, which are built from exponential maps, i.e. 𝔾ₐ-actions.

## Characteristic 0, n ≥ 3: open

- The main candidate counterexample is the **Russell cubic**, x + x²y + z² + t³ = 0, and more generally the **Koras–Russell threefolds**.
- **Makar-Limanov (~1996)** showed the Russell cubic is not 𝔸³, using his invariant.
- However, **Dubouloz (~2009)** showed its cylinder has *trivial* ML invariant. So that invariant cannot decide whether (Russell cubic) × 𝔸¹ ≅ 𝔸⁴.
- Koras–Russell threefolds were later shown to be **𝔸¹-contractible** in motivic homotopy theory. I believe this is due to Hoyois–Krishna–Østvær and Dubouloz–Fasel, around 2016–2018, though I'm less certain of the exact attributions and dates. So that tool also fails to tell them apart from 𝔸³ stably.
- I am not aware of any resolution of the characteristic-0 case for n ≥ 3 up to my cutoff. However, I can't rule out a very recent preprint.

## Related context

- **Original form.** Zariski's original question (around 1949) was the *field* version: does K(x) ≅ L(y) imply K ≅ L? This was answered negatively over ℂ by **Beauville–Colliot-Thélène–Sansuc–Swinnerton-Dyer (1985)**, who found stably rational but non-rational varieties.
- **General varieties.** Cancellation fails for general affine varieties. Examples include **Hochster (1972)**, a ring over ℝ coming from the tangent bundle of S², and **Danielewski (1989)**, the surfaces xy = z² − 1 versus x²y = z² − 1 over ℂ. Neither of these involves affine space itself.

CUTOFF: June 2026 (estimate; my knowledge of 2025–2026 preprints in this area is thin)
