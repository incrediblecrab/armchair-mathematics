[
  {
    "idea": "Search the second-row occupation threshold and the observed shoulder maximum in the same non-dyadic row. Start with n=1281 and 1282, then the threshold-tuned case (n,k)=(1568,783).",
    "why": "No counterexample is reported, and the whole-row certificates through n=1280 favor the conjecture. This is the cheapest proposed way to test both a discrete change in the counting formula and the region where earlier rows retained the largest ratios.",
    "compute": "Set K=floor((n−2)/2) and T=ceil(log₂ n)+1. Test centers from K−1 through ceil((2−√2)n)+4, padding the input by T+1 on each side. Compute A_i=Σ_{s=i}^n (−1)^(s−i) binom(2s−1,s−i) binom(n,s)²(n−s)!. Recover P_{n,i} by subtracting (f^λ)², computed by hook lengths, for every partition λ of n with λ₂=i+1. This is exhaustive because n<3(i+2) throughout these stencils. For even n the subtraction at K is exactly Catalan(K+1)² and at K+1 it is zero. Apply L to the corrected integers.",
    "progress_signal": "Record the largest ratio in the tested band at each positive depth. A negative corrected entry, independently rebuilt by Gessel differencing and reported as (n,k,t,(L^tP_n)_k), refutes the conjecture. Entry into q≤3/8 excludes only the tested site as a first failure."
  },
  {
    "idea": "Certify fixed right defects for every n≥1281: start with d=9 at depth 4, then extend through d=16 and finally d=24.",
    "why": "One polynomial sign calculation can settle an unbounded set of row sizes and all later depths at a site. Starting at d=9 keeps the first barrier polynomial’s degree at most 576 and avoids repeating the reported fixed-iterate checks for d≤8.",
    "compute": "Use T=4 for d=9 and initially T=ceil(log₂ d)+1 otherwise. For |e−d|≤T+1, interpolate P_{n,n−e} from squared hook sums at n=2e,…,4e; its degree is at most 2e on n≥2e. Form F_{j,e}=(L^jP_n)_{n−e} symbolically. Test F_{j,d}>0 through T and H=3F_{T,d}²−8F_{T,d−1}F_{T,d+1}≥0 on integer n≥1281. Try forward differences at 1281 first; if inconclusive, isolate real roots and test the resulting integer intervals and integer roots.",
    "progress_signal": "Positive central iterates and H≥0 exclude that defect as a first-failure site at every depth. A negative H selects sizes for deeper iteration; only a negative evaluated F at an explicit integer n is a counterexample."
  },
  {
    "idea": "Test moving Tracy–Widom flanks by exact Gessel differences. Start at n=1314 with k=66,67,78,79 and n=1324 with k=62,63,82,83; reserve matched lattice phases for the larger calculation.",
    "why": "These small non-dyadic rows test offsets of order n^(1/4) and n^(1/3) on both sides of the edge. For the phase comparison, n=4096,4112,4128,4144 share targets k=112,113,144,145, none of which was settled by the reported n=4128 central stencil.",
    "compute": "Use T=ceil(log₂ n)+1 for the first two rows. For the matched family take m=2^p, p≥2, n=m⁶+r m³/4 with r=0,1,2,3, and k=2m³±m²+u with u=0,1. Use T=p+3 on the left and T=ceil(5p/2)+3 on the right. Reconstruct the union of radius-(T+1) stencils by adjacent Gessel cumulative differences, using primes greater than 2n with product greater than n! for CRT. Lift the counts before applying integer L.",
    "progress_signal": "Test each center at every depth until it reaches the local barrier or the stencil ends. Report a negative integer iterate, not a negative auxiliary Toeplitz minor or a discrepancy from a limiting curvature."
  },
  {
    "idea": "Use a balanced tableau to skip protected left-tail sites and search the first remaining index. Treat k=8 across all row sizes as the inexpensive fixed-index case.",
    "why": "A single hook-length calculation can exclude a site before any determinant is needed. This targets the left boundary of the unprotected region rather than duplicating searches near the maximum ratio.",
    "compute": "For the balanced partition λ of n into k positive parts, set f=f^λ and B=(k²−1)^(2n)/f⁴. Transposition gives P_{n,k}≥f², and tableau row-word encoding gives P_{n,s}≤s^(2n), hence q_k≤B. For k=8 write n=8h+r. In each residue class find an anchor with 8B≤3 and certify B(h+1)≤B(h) thereafter by nonnegative forward differences of the degree-16 polynomial [∏_{j=1}^8(n+j)]²−63⁸[∏_{j=1}^8(λ_j+9−j)]². Check the remaining n≥1281 below the anchor using exact counts. For moving k at n=m⁶, m≥8, the balanced bound already protects k≤m; start at m+1 and skip further sites with 8B≤3.",
    "progress_signal": "Where the bound is inconclusive, compare 8P_{n,k−1}P_{n,k+1} with 3P_{n,k}² exactly. A ratio above 3/8 nominates a site for inward L iteration; it does not refute the conjecture."
  },
  {
    "idea": "Screen the farther upper flank n=m², k=2m+floor(m^(5/6)), starting at (1296,91), with exact two-site occupation bounds.",
    "why": "The offset is of order n^(5/12), farther from the edge than the other flank tests but still sublinear in √n. Rank this after direct stencils because summing two-site coefficients can cost more than reconstructing the counts it bounds.",
    "compute": "On a radius-ceil(log₂ n) stencil bound each input between max(0,W({i})−Σ_{j>i}W({i,j})) and W({i}). Compute W(S)=(n!)²[x^(2n)]exp(x²)det(K_ab) for a,b in S, with K_ab=Σ_{h≥0}J_{a+h}(2x)J_{b+h}(2x), truncating exactly at degree 2n. Propagate rational intervals inward with L. If a sign is unresolved, rebuild the required input stencil by exact Gessel differences and iterate over integers.",
    "progress_signal": "A strictly positive lower bound clears an entry at that depth. An interval admitting negativity only triggers reconstruction; the certificate is the explicit negative permutation-count iterate."
  }
]
