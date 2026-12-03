**Status:** as far as I know, VP versus VNP is still open. I am not aware of any accepted proof in either direction, so I have no resolver, date, direction or method to give. I can't check anything from the months just before today (December 2026), so a very recent result could have escaped me, but I know of no credible claim.

**Best known lower bounds for the permanent**

*Determinantal complexity, dc(perm_n)* (the measure most directly tied to the conjecture, which needs it to be superpolynomial):
- **Mignon–Ressayre (2004):** dc(perm_n) ≥ n²/2 in characteristic 0.
- **Cai–Chen–Li:** a quadratic bound in characteristic ≠ 2, which I recall as (n−2)(n−3)/2.
- **Landsberg–Manivel–Ressayre:** the n²/2 bound also holds for the orbit-closure ("border") version relevant to geometric complexity theory.
- **Yabe:** about (n−1)²+1 over the reals; I am fairly, but not fully, confident of the exact form.
- **Upper bound:** 2ⁿ−1 (Grenet). For n=3 the exact value is 7 (Alper–Bogart–Velasco).

So the gap is quadratic versus exponential, and the quadratic barrier has stood for about two decades.

*General models:*
- **Circuits:** nothing beyond the Baur–Strassen-type Ω(N log d) bounds for general circuits; I don't know of any stronger bound specific to the permanent.
- **Formulas and branching programs:** only small polynomial bounds are known. These are Kalorkoti-style bounds (about n³ for n×n determinant-like polynomials) and quadratic bounds for explicit polynomials by Chatterjee–Kumar–She–Volk. I am unsure of the exact best statement for the permanent itself.

*Restricted models* (where strong bounds exist):
- **Monotone circuits:** exponential (Jerrum–Snir).
- **Noncommutative branching programs and formulas:** exponential (Nisan, 1991).
- **Multilinear formulas:** n^Ω(log n) (Raz, 2004).
- **Constant-depth circuits:** superpolynomial bounds in characteristic 0 or large characteristic (Limaye–Srinivasan–Tavenas, 2021). They are proved for iterated matrix multiplication and transfer to the determinant and permanent. I believe Forbes later extended this to all fields, but I am less sure of the details.
- **Homogeneous depth-4 with restricted bottom fan-in:** 2^Ω(√n) (Gupta–Kamath–Kayal–Saptharishi), plus related work by Kayal, Saha, Limaye, Srinivasan, Kumar and Saraf. Depth-reduction results (Agrawal–Vinay, Koiran, Tavenas) show that strong enough bounds of this kind would separate VP from VNP, but the known ones fall short.

**Related partial results**
- **Monotone analogue:** monotone VP ≠ monotone VNP is proved (Yehudayoff, around 2019).
- **Geometric complexity theory:** Bürgisser–Ikenmeyer–Panova (2016) showed that occurrence obstructions cannot separate the permanent from the determinant. Multiplicity obstructions are not ruled out.
- **Link to Boolean complexity:** Bürgisser showed, assuming the generalised Riemann hypothesis, that VP = VNP over ℂ would imply non-uniform collapses on the Boolean side.

CUTOFF: June 2026
