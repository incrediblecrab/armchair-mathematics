# Status of the generalized Lax conjecture

**As far as I know it is still open.** It has been neither proved nor disproved in its cone form. The original conjecture and the strong polynomial form are settled, the cone form is known only in special cases, and there are results showing any proof will need large representations. I am not aware of any accepted resolution up to my cutoff. A recent preprint could exist that I don't know about.

## The forms of the conjecture

1. **Original Lax conjecture (3 variables).** Every hyperbolic polynomial in 3 variables has a definite determinantal representation p = det(xI + yA + zB) with A, B real symmetric. **This is proved.** It follows from Helton and Vinnikov's theorem on real zero polynomials in two variables (published around 2007). Lewis, Parrilo and Ramana (around 2005) observed that this theorem implies the Lax conjecture.

2. **Strong polynomial form (n variables).** Every hyperbolic polynomial, or some power of it, has a definite determinantal representation. **This is false.** A dimension count already rules out the version without powers. Brändén (around 2011, "Obstructions to determinantal representability") also showed that no power of certain hyperbolic polynomials is determinantal. His example was the basis generating polynomial of the Vámos matroid.

3. **Generalized Lax conjecture (the cone form).** Every hyperbolicity cone is spectrahedral, meaning it is a linear slice of a PSD cone. An equivalent statement: for each hyperbolic p there is a hyperbolic q whose cone contains that of p, such that q·p has a definite determinantal representation. **This is open, to my knowledge.**

## Partial results I'm fairly confident about

- **Brändén (around 2014):** hyperbolicity cones of elementary symmetric polynomials, including the derivative cones of the orthant, are spectrahedral.
- **Specialized Vámos polynomial:** its hyperbolicity cone was shown to be spectrahedral, by Kummer I believe. So Brändén's obstruction to the polynomial form does not refute the cone form.
- **Netzer and Sanyal (around 2015):** smooth hyperbolicity cones are spectrahedral shadows. This is a weaker property than being spectrahedral.
- **Saunderson (around 2018):** gave a spectrahedral representation of the first derivative relaxation of the PSD cone.
- **Raghavendra, Ryder, Srivastava and Weitz (around 2019):** some hyperbolicity cones, including certain derivative cones, need spectrahedral representations of exponential size. This limits any constructive proof but does not disprove the conjecture.
- **Amini and Brändén (around 2018, "Non-representable hyperbolic matroids"):** disproved some matroid-theoretic strengthenings. This does not settle the generalized Lax conjecture itself.
- **Kummer, Plaumann and Vinzant:** work on interlacers and sums of squares that relates determinantal representability to certificates of nonnegativity.

## Things I'm unsure of

- Whether every hyperbolicity cone is at least a spectrahedral shadow. I believe this is open in general.
- The exact years above. Each could be off by about a year.

CUTOFF: around mid-2025, though my stated knowledge cutoff is June 2026.
