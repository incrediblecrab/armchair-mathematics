**Short answer:** as far as I know, the conjecture is not resolved. The asymptotic form (average sensitivity O(d√n)) is still open for every d ≥ 2, the exact form has been disproved, and the best upper bound is √n times polylogarithmic factors for fixed d.

**The conjecture (Gotsman and Linial, 1994)**
- **Exact form:** among degree-d polynomial threshold functions (PTFs) on n variables, average sensitivity is maximized by the symmetric function that changes sign at the d middle layers of the cube.
- **Weak form:** the average sensitivity is O(d√n). This is the form most people mean.

**What is known**
- **d = 1:** this case is classical and true. Halfspaces have average sensitivity O(√n), with majority extremal.
- **First o(n) bounds for d ≥ 2 (around 2009–2010):** two groups, Harsha–Klivans–Meka and Diakonikolas–Raghavendra–Servedio–Tan, proved these independently. The merged paper (Diakonikolas, Harsha, Klivans, Meka, Raghavendra, Servedio, Tan, STOC 2010) gave a bound of roughly n^(1−1/(4d+6)), up to d-dependent constants.
- **Gaussian analogue (Kane, around 2010):** Daniel Kane proved the tight Gaussian-space versions, with Gaussian noise sensitivity O(d√ε) and Gaussian surface area O(d). The Gaussian version of the conjecture is therefore settled; the Boolean cube is the hard case.
- **Intermediate improvement (Kane, around 2012):** his structure theorem for poorly anticoncentrated Gaussian chaoses gave an exponent of about 5/6 + o(1), if I remember correctly.
- **Best bound I know of (Kane, around 2013):** "The correct exponent for the Gotsman–Linial conjecture" proves average sensitivity at most √n · (log n)^(O(d log d)) · 2^(O(d² log d)). This is n^(1/2+o(1)) for fixed d, so the exponent is right, but the polylog factors and the dependence on d are far from the conjectured d√n.
- **Restriction lemma (Kabanets, Kane and Lu, around 2017):** their random-restriction lemma for PTFs gives bounds of a similar √n · polylog(n) shape. I am unsure of the exact exponents and whether it strictly improves Kane's bound in d.
- **Exact form is false (Chapman, around 2018):** Brynmor Chapman's "The Gotsman–Linial Conjecture is False" (SODA 2018, I believe) gave counterexamples already at d = 2, showing the symmetric middle-layers function is not the exact maximizer. I don't recall for which n. This does not affect the O(d√n) form.

I am not aware of any later result that removes the polylog factors or gets a polynomial dependence on d, but I can't rule out recent work I haven't seen. Dates and venues marked "around" or "I believe" are from memory and may be off by a year.

CUTOFF: June 2026
