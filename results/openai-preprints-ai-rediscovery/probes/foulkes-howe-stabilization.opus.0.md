# The Foulkes–Howe map and Landsberg's polynomial-bound question

## What I'm fairly confident about

**The map and the conjecture.** Fix dim V large. The Foulkes–Howe map h_{a,b} is the natural GL(V)-equivariant map between Sym^b(Sym^a V) and Sym^a(Sym^b V). Concretely, it sends a product of b degree-a forms ℓ₁^a⋯ to the corresponding product, or dually it restricts to the variety of products of linear forms. Conventions for which index goes where differ between papers. Foulkes's conjecture (1950) says that for a ≤ b, the plethysm Sym^a(Sym^b) is contained in Sym^b(Sym^a) as GL-modules. Howe (1987) proposed proving this by showing h_{a,b} is injective, or surjective in the dual direction, for a ≤ b.

**Howe's map fails in general.** Müller and Neunhöffer showed by computer that h_{5,5} is not injective. So Howe's original claim is false. Foulkes's conjecture itself is still open in general.

**Propagation in b.** McKay showed that a good property of h_{a,b} at one value of b carries over to h_{a,b+1}. This turns the problem into finding the first b where it holds. Cheung, Ikenmeyer and Mkrtchyan used this with a computation at (5,6) to settle the a = 5 case of Foulkes. I believe that was around 2015–2017.

**Stable range.** Brion (early 1990s) proved, using geometric and invariant-theoretic methods, that for each a the map is surjective (in the appropriate direction) for all b large enough relative to a. So Foulkes holds "stably." His bound was either not explicit or very poor, far from polynomial in a.

**Landsberg's question and its GCT link.** Kadish and Landsberg (around 2014) connected the Foulkes–Howe map to padded polynomials and geometric complexity theory, specifically the coordinate ring of the Chow variety of products of linear forms. Landsberg then asked, I think in his GCT survey and/or his 2017 book *Geometry and Complexity Theory*, whether the threshold b₀(a) can be bounded by a polynomial in a.

## What I'm unsure about

I do not reliably know the current status of the polynomial-bound question. I have a vague sense that later work improved the explicit bound on b₀(a). I can't confidently attribute a polynomial bound, or a disproof, to specific authors or a specific year. I also can't say what method such a result used, so I won't guess. Please check recent arXiv work under math.RT, math.AG and cs.CC (search "Foulkes–Howe map" or "Hermite reciprocity / Chow variety coordinate ring") for the current answer.

CUTOFF: June 2026 (nominal). My actual reliable coverage of this niche topic seems to thin out well before that.
