**Status as far as I know: open.** I am not aware of a proof or a disproof of the constant 1/2. I can't rule out a recent resolution that I don't know about or can't reliably recall, and I won't guess at one.

**What I do recall, with reasonable confidence:**

- **Origin:** The question is attributed to Thøger Bang, from his 1951 paper solving Tarski's plank problem. It asks whether the base areas of finitely many cylinders covering a convex body in R^3 must sum to at least half the minimum area of a 2-dimensional projection of the body.

- **Best known general bound, 1/3 instead of 1/2:** This is due to Károly Bezdek and Alexander Litvak, in "Covering convex bodies by cylinders and lattice points by flats" (J. Geom. Anal., around 2009). They prove more generally that if cylinders with k-dimensional generators cover a convex body K in R^d, the sum of their base volumes, each measured relative to the projection of K, is at least 1/C(d,k). For d = 3 with line generators this gives 1/3.

- **How the 1/3 is proved:** As I remember it, the argument is a short volume count.
  1. Since the cylinders cover K, vol(K) ≤ Σ vol(K ∩ C_i).
  2. Each vol(K ∩ C_i) is at most (base area of C_i) × (longest chord of K parallel to the generator).
  3. A Rogers–Shephard-type inequality gives (projection area) × (longest parallel chord) ≤ 3·vol(K).
  4. Combining these gives Σ area(B_i)/area(P_i K) ≥ 1/3.

- **Ellipsoids, constant 1:** The same paper shows that for a ball or ellipsoid the relative base areas sum to at least 1, which is stronger than the conjectured 1/2. I believe the proof uses a rotation-invariant measure on the ball whose planar marginals are uniform on the disc, so each cylinder's measure equals its relative base area. I am less sure of this detail; it is my reconstruction, not a firm memory.

I do not know of any later improvement of the 1/3 for general convex bodies in R^3.

CUTOFF: June 2026
