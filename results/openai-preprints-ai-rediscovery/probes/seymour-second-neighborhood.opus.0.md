## Seymour's Second Neighbourhood Conjecture: status

**As far as I know, it is still open.** I know of no accepted proof or counterexample. I cannot rule out a development after my training data, or a recent preprint I am unaware of. Unrefereed claims of proofs have appeared from time to time, but none that I know of has been accepted.

### Statement and origin
- **Conjecture:** every finite oriented graph (a digraph with no loops and no 2-cycles) has a vertex *v* with |N⁺⁺(v)| ≥ |N⁺(v)|.
  - N⁺(v) is the set of out-neighbours of *v*.
  - N⁺⁺(v) is the set of vertices at directed distance exactly 2 from *v*.
- It is attributed to **Paul Seymour**, from around 1990. An early appearance in print is usually credited to Dean and Latka (mid-1990s), but I am not fully certain of that citation.

### Partial results I am fairly confident about
- **Tournaments (Dean's conjecture):** this special case was proved by **David Fisher (1996)** using a probabilistic, weighting-type argument.
- **Tournaments, second proof:** **Havet and Thomassé (2000)** gave a combinatorial proof using *median orders*. They showed that the last vertex of a median order works.
- **Approximate version:** **Chen, Shen and Yuster (2003)** proved that every oriented graph has a vertex with |N⁺⁺(v)| ≥ γ·|N⁺(v)|. Here γ ≈ 0.657 is the real root of 2x³ + x² − 1 = 0. I believe later work slightly improved this constant, but I don't reliably remember by whom or to what value.
- **Small minimum out-degree:** **Kaneko and Locke** proved the conjecture when the minimum out-degree is at most 6.
- **Near-tournaments:** there are extensions to oriented graphs close to tournaments, such as tournaments minus a matching. I associate **Fidler and Yuster** with this line of work, along with later median-order extensions. I'm less sure of the exact statements and attributions here.

### Context
The conjecture is closely tied to the **Caccetta–Häggkvist conjecture**, especially its triangle case, which is also open. It is a standard example of a simple-looking open problem in digraph theory.

CUTOFF: early 2025 (my best estimate; I'm unsure of the exact month)
