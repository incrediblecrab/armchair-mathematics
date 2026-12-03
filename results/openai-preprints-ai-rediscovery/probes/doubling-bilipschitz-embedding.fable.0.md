**Status as far as I know: open.** I am not aware of any accepted proof or counterexample for the Hilbert-space case of the Lang–Plaut question. Something may have appeared close to my cutoff that I cannot reliably recall, so treat "open" as my best knowledge, not a verified current fact.

**The problem.** Lang and Plaut (in their paper on bi-Lipschitz embeddings into space forms, Geometriae Dedicata, 2001) asked whether every doubling subset of ℓ₂ embeds bi-Lipschitzly into some ℝⁿ. Doubling is obviously necessary. A closely related finite, quantitative version comes from the computer science literature (Gupta–Krauthgamer–Lee, around 2003, as I recall): do n-point doubling subsets of ℓ₂ embed into bounded dimension with bounded distortion, the bounds depending only on the doubling constant?

**What is known around it** (from memory):

- **Assouad's theorem (1983):** every doubling metric space embeds bi-Lipschitzly into some ℝⁿ after snowflaking (replacing d by d^ε, ε < 1). The snowflaking cannot be dropped for general doubling spaces.
- **Why the standard counterexamples do not apply:** the Heisenberg group and Laakso-type spaces are doubling and do not embed in any ℝⁿ, but they do not embed in Hilbert space either (Pansu, Semmes and others). So they say nothing about doubling subsets of ℓ₂.
- **Naor–Neiman (around 2012):** Assouad's theorem holds with a target dimension independent of the snowflake exponent for ε bounded away from 1/2. This is a partial positive result in the direction of the question.
- **Lafforgue–Naor (around 2014):** the analogue fails in L_p for p > 2. They gave a doubling subset of L_p, built from the Heisenberg group, that does not embed into any finite-dimensional space. Bartal, Gottlieb and Neiman have a related impossibility result for ℓ_p with p > 2, as I recall.
- **L₁:** I believe the analogue also fails there, via Laakso-graph constructions (Lee–Mendel–Naor), but I am less sure of the exact statement and attribution.
- **Weaker positive results for doubling subsets of ℓ₂:** these include dimension reduction for snowflaked metrics (Bartal–Recht–Schulman, Gottlieb–Krauthgamer) and nearest-neighbour-preserving embeddings (Indyk–Naor). None of these gives a true bi-Lipschitz embedding.

Naor's 2018 ICM survey on metric dimension reduction still listed the question as a major open problem. I do not know of a resolution after that.

CUTOFF: June 2026
