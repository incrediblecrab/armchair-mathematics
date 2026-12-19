[
  {
    "idea": "Isolate the doubleton in w=(r,1^a,2,1^b), starting with 13≤r≤24 and 0≤a≤4.",
    "why": "The reported evidence favors the conjecture. The known failure of E₂ uses an input not known to be reachable; here the input is both reachable and provably stable. One successful stability test covers every trailing run length b.",
    "compute": "For m=⌊r/2⌋ and e=r mod 2, the one-block formula gives rP=[u^m]K(uX)H(uY)H(uZ), with K(s)=Σ_j binom(m+j,2j+1−e)s^j. The negative Chebyshev zeros of K and H make this a positive multiple of a specialized elementary symmetric polynomial. Singletons preserve stability. After E₂, test the actual b=0 slices first. Then Sturm-test P(s+q,s−1,s+1) on intervals cut out by the generic square-free pencil’s exceptional parameters; closure covers endpoints if all intervals pass.",
    "progress_signal": "A stable pencil clears all b≥0 for that (r,a). If the pencil fails, test b=0,…,12 and report only an actual word, index, integer slice S, and whole-line Sturm count below deg(S/gcd(S,S′)) for its square-free part."
  },
  {
    "idea": "Test odd quintics for every even-size prefix v in w=(v,13+2n,1,2,1), n≥0; reserve odd sextics for a second pass.",
    "why": "For i=⌊|w|/2⌋−5, the quadratic γ-discriminant is an exact failure criterion, not a guess about where a common separator lies. Its polarization requires only pairs of prefix states.",
    "compute": "Put p=x−1. Use the nonnegative prefix basis p^a(y²+z²)^b(yz)^(2c), truncated at 2a+2b+4c≤12. For each basis state h apply the ordered suffix and extract (A_h,B_h,C_h) from S_h=(1+t)^5(A_h+B_h z+C_h z²), z=t/(1+t)². Test D_hk=B_hB_k−2(A_hC_k+A_kC_h) on the nonnegative integers. The weight bound gives row degree ≤18 in n, so 37 exact samples determine each D_hk. If this succeeds cheaply, use weight 14 and the four-linear cubic discriminant for (v,2R+1), R≥7, at degree six; its mixed entries have degree ≤84 in R.",
    "progress_signal": "Entrywise nonnegativity clears every reachable prefix in the family. For a negative entry, test actual prefixes, starting with even |v|≤16. Only a negative discriminant after contraction with an actual prefix gives a witness; retain the word, i, and exact γ-coefficients."
  },
  {
    "idea": "Use the four attainable prefixes (4), (2,2), (3,1), (2,1,1) for fixed-degree searches, starting with the octic suffix (2n,1,6n+1,2) at i=4n−4.",
    "why": "The four prefixes vary two independent coefficients, unlike the affine line already tested. Three exact propagations recover the fourth, and the linear-size suffix admits a modest all-n calculation.",
    "compute": "In the stated order the raw prefixes are x[(Y+Z)²+A·YZ+B·X(Y+Z)] with (A,B)=(6,2),(8,3),(10,3),(12,4). Test n=1,…,7 directly. For n≥8 retain raw y,z-degree ≤16: the x-column degrees telescope to ≤8 and the two growing blocks cost ≤16 each, so n=8,…,48 determines every octic coefficient. Factor square-free over Q(n); isolate exceptional parameters from denominators, leading coefficients, discriminants and pairwise resultants. Sturm-test one integer per occupied interval and every exceptional integer. The same three prefix propagations can screen the finite suffixes (π,2), π permuting (1,2,4,8,16), at i=0,…,10.",
    "progress_signal": "Either certify all four octic families for every n≥1 or return a failing integer corner with its slice and Sturm deficit. No interior mixing weight is a witness."
  },
  {
    "idea": "Test a noncontiguous 5×5 Toeplitz minor for the same four prefixes followed by 12n+1, at i=2n and n≥8.",
    "why": "This probes growing slice degree with a larger minor than those already certified. It needs only 25 entries, and one univariate sign decision per prefix covers infinitely many n.",
    "compute": "Set d=4n+2 and extract c_j at raw exponents (4n,2j+1,2(d−j)+1). Form (c_(n+p−q)) for rows p=(0,1,3,4,6) and columns q=(0,2,3,5,6). Normalize every entry by the same positive transition from xy⁴ at j=n. In the block determinant the factorial arguments differ from this reference by constants, so the normalized entries are rational in n. Clear positive denominators and isolate the determinant numerator’s real roots to test its sign at integers.",
    "progress_signal": "A negative value gives a short exact certificate: prefix, n, i, the 25 unscaled integer entries and their determinant. Nonnegativity excludes only this minor."
  },
  {
    "idea": "Screen the opposite end of the γ-polynomial for w=(2,π,12n), with π permuting (1,4,7), i=2n+1 and 1≤n≤128.",
    "why": "A collision near t=−1 can escape tests using the first few slice coefficients. Here a quartic derivative test probes that region even when the slice has degree above 500.",
    "compute": "Sum both initial branches and use the exact final-block determinant for the coefficients of S. Put q=2n+3. Expand S(−1+ε) modulo ε⁹ and recover γ_q,…,γ_(q−4) successively from S(t)=Σ_j γ_j t^j(1+t)^(2q−2j). These determine G^(q−4) for G(z)=Σ_j γ_j z^j. Sturm-test that derivative at its actual degree, skipping it if identically zero.",
    "progress_signal": "A nonreal derivative root implies a nonreal γ-root by Rolle’s theorem. Confirm any hit with the ordered word, i, full integer S and square-free Sturm deficit; a passing derivative does not clear S."
  },
  {
    "idea": "Test large star/path separation in two-block words (2p,2q+1), 4≤p≤40, q∈{1,⌊p/4⌋,p}, at i=0 and i=q; skip sizes already cleared.",
    "why": "This is a low-cost direct slice search. The extreme first-block monomials xy^(2p) and xz^(2p) separate increasingly with p, rather than staying at the separation of the previously tested two-edge prefix.",
    "compute": "Expand E_(2p)x once per p. For d=p+q−i, apply the second block determinant from each prefix monomial to (2i,2j+1,2(d−j)+1), j=0,…,d. Keep the two extreme columns for comparison, but sum every column with its actual prefix multiplicity before testing S.",
    "progress_signal": "A whole-line Sturm count for S/gcd(S,S′) below its degree certifies the specific (p,q,i). Loss of interlacing between the extreme columns alone does not."
  },
  {
    "idea": "Seek common octic separators for arbitrary switches between A=(2,5,1) and B=(1,5,2), after any composition of 4.",
    "why": "A short passing suffix would cover all longer switch histories, not just a finite grid. The candidate separator points come from the reference octic Σ_j binom(16,2j)t^j and can be tested exactly.",
    "compute": "For k≥2 motifs take i=4k−6. Try suffix lengths ℓ=1,…,8. For every length-ℓ suffix propagate the y,z-symmetrizations of (x−1)^a y^(2b)z^(2c), a+b+c≤8. Set x=1, extract raw y,z-degree 16, and require signs +,−,+,−,+ weakly at −1,−1/2,−1/6,−1/32,0, strictly on the y²+z² state. That state has positive coefficient in every eligible prefix: the root with one child bearing the remaining leaves supplies its z² term, and symmetry supplies y².",
    "progress_signal": "A passing ℓ gives four roots in (−1,0) and four reciprocal roots for every k≥max(2,ℓ); check shorter words directly. A missed separator triggers Sturm tests on actual motif words, not a counterexample claim."
  },
  {
    "idea": "Split actual slices by root-degree parity for (2R,π,2R), 4≤R≤32, with π permuting (1,3,4).",
    "why": "This decomposition tests two classes of finished trees whose mixing weight is forced to be one. It is independent of splitting the initial tree into star and path.",
    "compute": "Start the root-excluded enumerator H at 1 and update H←[u^r]H(U,V,W)/(1−uV) in block order. The denominator marks the ordered forest attached to the unweighted root. Let [t^j]h_k=[x^k y^(2j)]H(x,y,1). Since N is even, full ee is odd, giving S_i=h_(2i)+h_(2i+1). Test every slice of formal degree at least six. A second grid uses (2a,1,2b+1,2) and its reverse, 2≤a,b≤24, at i=⌊N/4⌋ and its two neighbors.",
    "progress_signal": "Record weak interlacing as structural evidence, but decide the actual sum by square-free Sturm count. Only a deficit at weight one, with the word, index and summed coefficients, refutes the conjecture."
  },
  {
    "idea": "Decide the movable-cut decics for w=(5,2hn,2n²+1,2(8−h)n,3), 1≤h≤7, n≥1, at i=n²+8n−6.",
    "why": "The quadratic-size middle block distinguishes this from the cuts already tested. Checking every integer scale can detect a bounded failure interval that sparse large-n sampling would miss.",
    "compute": "Retain raw y,z-degree ≤22. For n≥12 all growing blocks exceed that bound. The x-column degrees telescope to ≤22, and the y,z columns cost ≤22(1+2+1), giving coefficient degree ≤110 in n. Interpolate at n=12,…,122 for each h and check n=1,…,11 directly. Reduce to the quintic-or-lower γ-polynomial, factor square-free over Q(n), and partition the parameter axis by leading coefficients, denominators, discriminants and pairwise resultants.",
    "progress_signal": "Sturm counts at one integer per occupied interval and at exceptional integers decide the entire family. Recompute any failure at its specific (h,n) to give the integer decic and exact root deficit."
  },
  {
    "idea": "Use triangular transfer matrices to decide periodic sextics for every repeat count, starting with (1,(2,5,5,2)^k,2) at i=7k−5, k≥1.",
    "why": "This tests unbounded word length rather than unbounded block size. It is exact, but the discriminant expansion and certified tail cutoff can be costly, so it ranks behind the polynomial-parameter tests.",
    "compute": "Use p=x−1, a=y+z, b=y−z with weights 2,1,1 and truncate at weight 14. In weight order then decreasing p-degree, E_r is triangular with diagonal d_r=[u^r](1−u)^(−j)(1+u)^(−l) on p^h a^j b^l. The period diagonal is d₂²d₅². After the zero-eigenvalue transient, each γ-coefficient and its cubic discriminant is a sum of P_c(k)c^k with positive integer bases. Combine equal bases, bound lower bases against the leading nonzero term, and check every earlier k exactly. The same method at weight 12 covers (2,5,1)^k(1,5,2)^k at i=8k−6.",
    "progress_signal": "A certified tail sign plus the finite prefix decides all k; test degree drops at their actual degree. A negative cubic discriminant at an integer k gives the ordered word, index and four integer γ-coefficients as a certificate."
  }
]
