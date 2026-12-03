# Zariski cancellation problem over ℂ

**Short answer:** Over ℂ it is settled affirmatively for n = 1 and n = 2 and, as far as I know, remains open for every n ≥ 3. I am not aware of any accepted resolution in characteristic 0 in dimension 3 or higher, though I cannot rule out very recent work I have not seen.

## Settled cases

**n = 1 — yes.** Abhyankar, Eakin and Heinzer, 1972 (J. Algebra, "On the uniqueness of the coefficient ring in a polynomial ring").
- They proved more: cancellation holds for all one-dimensional affine domains, over any field.
- The method is purely algebraic.

**n = 2 — yes.** Fujita (1979, Proc. Japan Acad.) and Miyanishi–Sugie (1980, J. Math. Kyoto Univ.) in characteristic 0.
- The method is the theory of open algebraic surfaces and logarithmic Kodaira dimension.
- Miyanishi's characterisation: a smooth affine surface is the plane if its coordinate ring is factorial, has only trivial units, and the surface contains a "cylinderlike" open set U × A¹.
- Fujita and Miyanishi–Sugie showed that log Kodaira dimension −∞ forces such a cylinder.
- A surface X with X × A¹ ≅ A³ inherits factoriality, trivial units and log Kodaira dimension −∞, so X ≅ A².
- Russell (1981, Math. Ann.) extended this to perfect fields of any characteristic.
- Crachiola and Makar-Limanov (about 2008, J. Algebra) gave a purely algebraic proof using locally nilpotent derivations and exponential maps.
- Bhatwadekar and Gupta (about 2015) removed the perfectness hypothesis; I am less sure of the exact date and attribution here.

## n ≥ 3

**Characteristic 0 (including ℂ): open.** What is known:
- **Necessary properties:** a counterexample X would be smooth, contractible, factorial, with trivial units and log Kodaira dimension −∞.
- **Main candidate:** the Koras–Russell cubic threefold x + x²y + z² + t³ = 0.
  - Makar-Limanov (1996) showed it is not A³, using what is now called the Makar-Limanov invariant.
  - Whether its cylinder is A⁴ is unknown.
  - Dubouloz (about 2009) showed the cylinder has trivial Makar-Limanov invariant, so that invariant cannot decide the question.
  - Hoyois–Krishna–Østvær showed the threefold is stably A¹-contractible, and Dubouloz–Fasel showed it is A¹-contractible unstably (both mid-to-late 2010s, exact years uncertain). So motivic homotopy invariants do not distinguish it from A³ either.

**Positive characteristic: no.** Neena Gupta, 2014.
- For n = 3 (Invent. Math.), she used Asanuma's threefold x^m y = F(z,t), where F is a non-trivial line in A². Such lines exist only in characteristic p.
- Asanuma (1987) had shown its cylinder is A⁴. Gupta showed the threefold is not A³ via the Derksen and Makar-Limanov invariants.
- She then extended this to all n ≥ 3 (Adv. Math., 2014).
- The construction does not transfer to ℂ, because the Abhyankar–Moh–Suzuki theorem says all lines in the plane are trivial in characteristic 0.

## Related caveat

The *general* cancellation problem (X × A¹ ≅ Y × A¹ implies X ≅ Y) fails over ℂ, but none of the known counterexamples has an affine space as one of the two varieties:
- Danielewski's surfaces xy = z² − 1 and x²y = z² − 1 (1989, with Fieseler's later analysis).
- Contractible threefold examples by Dubouloz, Moser-Jauslin and Poloni (around 2011).

CUTOFF: June 2026
