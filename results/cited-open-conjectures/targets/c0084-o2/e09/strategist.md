[
  {
    "idea": "Look for a zero x with exactly one positive vertex z above it, two ranks higher. In the triangle (m_ab,m_bc,m_ac)=(3,3,∞), test w=(ac)^i b (ca)^j b (ac)^k for 1≤i,j,k≤3, with J empty.",
    "why": "The two occurrences of b create different braid sites, cbc and aba. If z is the sole positive in [x,w], the length difference of two rules out a reflection edge x→z by parity. This directly excludes the off-diamond detectors that spoiled the logged example.",
    "compute": "Reduce each top and enumerate only its upper seven ranks of corank 0 through 6, extending to corank 7. For each vertex y there, every upward neighbor is still in the band: reverse all single-letter deletion edges, retaining nonreduced deletion products, and compute q_w(y)=updegree(y)−(ℓ(w)−ℓ(y)). Propagate the identities of reachable positives downward along covers, keeping up to two distinct identities so two paths to the same z count only once.",
    "progress_signal": "A singleton positive identity z at a zero x with ℓ(z)=ℓ(x)+2 is a hit. Output reduced x,z,w and the degrees at x, z, and every upward neighbor of x. If the test misses, distinguish diamonds spoiled by a positive middle from those spoiled by a positive outside the diamond."
  },
  {
    "idea": "Look one cover below a degree increase forced by an infinite dihedral subgroup. In the compact hyperbolic triangle (6,6,3), use the root plane P spanned by α_a and b(α_c), and its simple-generator conjugates.",
    "why": "The normalized roots have inner product −2, so the plane subgroup is infinite. In a nonprincipal slice with 2k+1 vertices, an upward edge y→z from slice degree k to k+1 forces q_w(z)>0 whenever q_w(y)=0, by Proposition 3.3. This supplies a positive witness before searching for x; it does not rely on realizing the failed five-vertex A₂ slice.",
    "compute": "Enumerate full-support tops through length 12 with J empty. In each exact interval graph, keep edges whose root label lies in P and take connected components; this uses the full plane subgroup without truncating its reflections. In odd components of size at least seven, find the indicated edges with q_w(y)=0. For every lower cover x of y labeled outside P, check x and its entire upward reflection star in the original graph.",
    "progress_signal": "Report separately how many odd components form, how many supply a zero y with a forced positive successor, and the minimum number of positive upward neighbors at a zero predecessor x. Zero in the last count certifies x<y<z≤w; an odd component alone does not."
  },
  {
    "idea": "Search tops saturated on two different sides in the triangle (3,6,∞): take I={a,b}, K={b,c}, and w=max(W_I u W_K) for every minimal double-coset representative u of length at most eight.",
    "why": "Lemma 6.1 and inversion make defect constant on each W_I–W_K double coset below w. A positive double coset D can therefore be tested as a whole: it is visible from x precisely when some element of D is an upward reflection image of x. This separates Bruhat comparability from reflection incidence without mistaking a nonmaximal representative for a missing detector.",
    "compute": "The tops have length at most 17. Build each full interval by subwords and compute degrees by deletions before grouping vertices into double cosets; quotient valency is not the degree. For each zero coset C, set x=max C. Mark every positive D with x≤max D, then test whether the full upward star of x meets any marked D. Use J empty for the final certificate.",
    "progress_signal": "Tabulate the number of incident positive cosets only for sources with at least one marked D. A zero count gives the explicit positive witness z=max D and a clean star at x. If every count is positive, the computation excludes this bounded family rather than merely showing that particular representatives failed."
  }
]
