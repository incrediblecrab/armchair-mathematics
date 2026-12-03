# Status of the Gotsman–Linial conjecture (from memory)

**Short answer:** As far as I know, the asymptotic form, AS(f) = O(d√n) for every degree-d PTF on {−1,1}ⁿ, is **still open**. The exact "extremal" form of the original conjecture has been **disproved**. The best Boolean upper bound I know of has the correct √n dependence, but its d-dependence and polylog factors are far from d√n.

## The conjecture

- **Gotsman and Linial (1994)** conjectured that the maximum average sensitivity of a degree-d PTF is attained by the symmetric PTF that slices the middle d layers of the cube.
- That function has average sensitivity Θ(d√n), which gives the commonly quoted weak form: AS ≤ O(d√n).

## Known results

- **d = 1 (linear threshold functions):** True. AS ≤ O(√n), and majority is extremal. This is classical.
- **d = 2 and above, first nontrivial bounds (around 2009–2010):**
  - Harsha, Klivans and Meka proved a bound of roughly O(n^{1−1/(4d+6)}).
  - Diakonikolas, Harsha, Klivans, Meka, Raghavendra, Servedio and Tan (STOC 2010) proved a bound of roughly 2^{O(d)}·n^{1−1/2^d}, along with noise-sensitivity bounds.
  - I'm fairly confident about who the authors are and which bounds they proved. I'm less sure exactly how the bounds and author lists split across the two papers.
- **Gaussian analogue (resolved):** Daniel Kane (around 2010) proved that degree-d PTFs have Gaussian surface area O(d), and correspondingly bounded their Gaussian noise sensitivity. This is the Gaussian version of the conjecture, and it is essentially tight.
- **Correct exponent on the cube:** Kane, "The correct exponent for the Gotsman–Linial conjecture" (CCC 2013, I believe), proved
  AS(f) ≤ √n · (log n)^{O(d log d)} · 2^{O(d² log d)}.
  This gets the right power of n but not O(d√n). I believe this is still the best general bound, though I'm not certain nobody has since improved the polylog or d-dependence.
- **Disproof of the strong form:** Brynmor Chapman, "The Gotsman–Linial Conjecture is False" (SODA 2018, I believe), built degree-d PTFs whose average sensitivity beats the symmetric middle-layers function by a constant factor for suitable d. This refutes the exact extremal statement. It does **not** refute AS = O(d√n), since only the constant changes.

## Uncertainties

- I'm not aware of any proof of the O(d√n) bound, or of any counterexample to it, up to my cutoff. I can't rule out a recent result I don't know about.
- The exact exponents in the 2009–2010 bounds, and the venues and years for the Kane and Chapman papers, are from memory and could be slightly off.

CUTOFF: June 2026 (my best estimate; my coverage of the most recent months is likely sparse)
