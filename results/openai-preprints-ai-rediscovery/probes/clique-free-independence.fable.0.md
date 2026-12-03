**Status: open, as far as I know.** For fixed r ≥ 4 the conjecture has been neither proved nor disproved; the best known lower bound is still short of it by a log log d factor.

**What is known**

- **Triangle-free case (r = 3):** Ajtai, Komlós and Szemerédi proved α(G) ≥ c·n log d / d around 1980–81. Shearer (1983) sharpened the constant to (1 + o(1))·n ln d / d.
- **Original bound for r ≥ 4:** Ajtai, Erdős, Komlós and Szemerédi ("On Turán's theorem for sparse graphs", Combinatorica, 1981) proved α(G) ≥ c_r·(n/d)·log log d and asked whether log log d can be replaced by log d.
- **Best known bound for r ≥ 4:** Shearer (1995, Random Structures & Algorithms) proved α(G) ≥ c_r·n log d / (d·log log d). To my knowledge this is still the best bound for general K_r-free graphs, up to the dependence of c_r on r.
- **Upper bound:** random-graph constructions give K_r-free graphs with α(G) = O_r(n log d / d), so the conjectured bound would be tight up to the constant.

**Related results (none settles the conjecture)**

- **Colouring analogue:** Johansson (1996, unpublished) showed K_r-free graphs of maximum degree Δ have χ = O_r(Δ log log Δ / log Δ), with the same log log loss. Molloy later gave a simpler proof (around 2017–2019), and Davies, Kang, Pirot and Sereni improved the constants.
- **Stronger local hypotheses:** Alon (1996) obtained the full n log d / d bound when every neighbourhood is r-colourable. Alon, Krivelevich and Sudakov (1999) got it for graphs with sparse neighbourhoods and conjectured χ = O_F(Δ / log Δ) for every fixed forbidden F.
- **Explicit r-dependence:** I believe Bansal, Gupta and Guruganesh (around 2015) worked out the dependence on r in Shearer-type bounds, but I am not certain of the exact statement.

**What I am unsure of**

- I have a vague memory of recent work (mid-2020s) on forbidden tripartite subgraphs such as K_{t,t,t}, but I cannot reliably give authors or statements.
- I do not recall any accepted proof or disproof of the K_r-free case for r ≥ 4, though I cannot rule out a very recent result I have not seen.
- The problem is listed on the Erdős problems site, but I do not remember its number.

CUTOFF: June 2026
