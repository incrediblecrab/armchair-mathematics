**Short version:** as far as I can recall, the exact threshold is known only for a ≤ 5, the general bound is Brion's explicit but (I believe) super-polynomial one, and I do not know of a resolution of Landsberg's polynomial-bound question.

Notation: h_{a,b}: Sym^b(Sym^a V) → Sym^a(Sym^b V), with b(a) the smallest b from which it is surjective for all V.

**Background**
- **Hermite and Hadamard:** for dim V = 2 the map is an isomorphism (Hermite reciprocity). Hadamard's observation is that the kernel is the degree-b part of the ideal of the Chow variety of products of linear forms.
- **Foulkes (1950):** conjectured that for a ≤ b, Sym^a(Sym^b V) embeds in Sym^b(Sym^a V) as a GL(V)-module.
- **Howe (1987):** conjectured the stronger statement that h_{a,b} itself is surjective for all b ≥ a.
- **Müller–Neunhöffer (around 2005):** showed by computation that the square case a = b = 5 is not an isomorphism, so Howe's conjecture is false as stated. Foulkes's weaker multiplicity conjecture remains open in general.

**What is known about b(a)**
- **Propagation (McKay, around 2008):** if h_{a,b} is surjective for some b, it is surjective for all larger b. So b(a) is a genuine threshold.
- **a = 2:** classical; surjective for all b ≥ 2.
- **a = 3:** surjective for all b ≥ 3. I attribute this to Thrall and to Dent–Siemons (around 2000), with moderate confidence.
- **a = 4:** McKay; surjective for all b ≥ 4.
- **a = 5:** Cheung–Ikenmeyer–Mkrtchyan (mid-2010s) computed the kernel of the 5,5 map and showed surjectivity at b = 6. So b(5) = 6, which also gives Foulkes's conjecture for a = 5.
- **General a:** Brion (1993, *Manuscripta Math.*) proved surjectivity for b sufficiently large relative to a. Brion (1997, a paper in French on graded modules attached to symmetric products) made the bound explicit.

I do not reliably remember Brion's exact formula and won't guess it. My recollection is that it is far from the linear behaviour one might hope for (b(a) close to a), and that this is what prompted Landsberg's question.

**Landsberg's question**
In his geometric complexity theory writings (the 2015 survey for geometers and the 2017 book *Geometry and Complexity Theory*), Landsberg asks whether the bound can be made polynomial in a. The geometric complexity interest is that surjectivity controls the coordinate ring and normalization of the Chow variety, with links to the Alon–Tarsi conjecture through work of Kumar and Kumar–Landsberg.

**Current status**
I do not know of a proof of a polynomial bound, or of a determination of b(a) for a ≥ 6. If this was settled recently, I have no reliable memory of who did it, when, or how, and I would rather say so than invent an attribution. Check arXiv (math.RT, math.AG, math.CO) for recent work.

CUTOFF: June 2026
