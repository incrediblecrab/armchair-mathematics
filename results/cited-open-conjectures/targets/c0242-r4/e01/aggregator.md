[
  {
    "idea": "Five occupied weights: the center and two reflected pairs. On n=2m>8192, set F(k)=1 exactly when |k−m| is 0, a, or b, with a odd and b even, 0<a<b≤m.",
    "why": "Five is the minimum possible support: four or fewer ones leave at least n−3 interpolation roots. This is the cheapest search because each odd a has at most one candidate pair (b,m), with no dimension cutoff.",
    "compute": "Write R_d(m)=∏_{i=0}^{d−1}(m−i)/(m+i+1). For each even b>a, bisect [b,b(b−1)] for the least m_b with b²R_b(m_b)≥a²R_a(m_b). These thresholds are nondecreasing in b: d²R_d rises and then falls, since (d+1)²R_{d+1}≥d²R_d exactly when m≥d(d+1). Thus R_a(m_b)−b²/[2(b²−a²)] strictly increases to 1/2. Double and bisect over even b for its first nonnegative value. Test for exact zero, b²R_b=a²R_a, and m_b≥4097, using integer cross-products.",
    "progress_signal": "A double equality gives centered alternating moments of orders 0 through 4 proportional to (0,0,0,0,a²b²), certifying δ=4. A failed crossing excludes every dimension for that a. For a=1 the sole crossing is (b,m)=(2,2), which gives a constant profile, not a counterexample."
  },
  {
    "idea": "Three adjacent blocks and their reflections in even dimension, including the six-weight one-point extension under the same ratio test.",
    "why": "One monotone search decides all dimensions for each radius triple. The extension is a different Boolean profile but does not require a separate polynomial-gcd search.",
    "compute": "Put n=2h>8192 and choose a<b<c with odd gaps. For the adjacent profile select |k−h| in {r,r+1} for r=a,b,c, requiring a≥1, c<h and gaps≥3. For the extension select just h−1−r and h+r for each r, allowing 0≤a and c≤h−2. Put u_r=r(r+1), D_r=C(2h,h+r)−C(2h,h+r+1). Both tests are D_b/D_a=(u_c−u_a)/(u_c−u_b) and D_c/D_b=(u_b−u_a)/(u_c−u_a). Compute D_y/D_x=(2y+1)/(2x+1)·∏_{i=x}^{y−1}(h−i)/(h+i+2). The first ratio increases strictly to (2b+1)/(2a+1): reject a target at or above that limit, otherwise bisect for the only possible equality and test the second. At fixed h, one can instead recover u_c=(D_b u_b−D_a u_a)/(D_b−D_a) and require 1+4u_c to be an odd square.",
    "progress_signal": "For adjacent blocks a double equality kills moments 0 through 3; the fourth is 2(−1)^(h+a)D_b(u_b−u_a)(u_c−u_b)≠0. For the extension, D_a−D_b+D_c=0 makes the odd-grid interpolant extrapolate to zero at 2h, and u_aD_a−u_bD_b+u_cD_c=0 removes its degree-2h−2 term. Either hit certifies a counterexample."
  },
  {
    "idea": "Four reflected residue pairs of odd period, starting with the explicit search instance n=65524 and m=1023.",
    "why": "This tests a dense profile using a quadratic pair-sum search. The proposed instance has only 130305 unordered offset pairs, and its prime parameter supplies an independent exact check of the surviving degree.",
    "compute": "Take n=p+3=2h with p>8192 prime, p≡1 mod 30, and odd 11≤m≤h. In Z[x]/(x^m−1), let c_j(a) be coefficient a of (x+x⁻¹−2)^j. Compute row h−1 by powering and row h by one multiplication. For 1≤a≤(m−1)/2 set v_a=(c_h(a),c_{h−1}(a)). Hash v_a+v_b and match its negative from a disjoint pair. Modular screening is sufficient for rejection only; verify matches over the integers. Select the four resulting residue pairs k−h≡±a mod m.",
    "progress_signal": "A zero vector sum kills the centered forward differences of orders n and n−2; reflection removes the intervening odd degrees. The order-(p−1) difference at 2 is the number of selected weights in [2,p+1] modulo p, strictly between 0 and p. Thus an integer match certifies δ=4 exactly; the starting instance itself is not a claimed match."
  },
  {
    "idea": "Three reflected adjacent blocks in odd dimension: merge the square-size, fixed-gap, and punctured-binary-face searches.",
    "why": "All three use the same two moment equations. At fixed dimension and two block positions, eliminating the third binomial coefficient leaves only a quadratic. A hit gives deficit at least five, not merely four.",
    "compute": "Set N=n+1. For each of three disjoint blocks select d−1,d and their reflections, with d<N/2. Write z_d=(N−2d)², w_d=(−1)^d C(N,d), P₁(z)=z−N and P₃(z)=z²−3(N−1)z−N. For two chosen blocks put A_j=Σw_dP_j(z_d). Solve A₁P₃(z)−A₃P₁(z)=0 for integer squares z giving an admissible third d=(N−√z)/2. If both A values vanish, reject: P₃(N)≠0. Test both original sums exactly. Prioritize n=4t²−1 with 3 dividing t≥48 and one d=2t²−t, where P₁ already vanishes, or n=60t+27 with t≥137 and two d values four apart. For binary-face gaps 2^p,2^q, fixing the first N−2d also lets one clear the binomial-ratio denominators and take a polynomial gcd in N.",
    "progress_signal": "The two exact sums, multiplied by 2/N, are the alternating moments against (n−2k) and (n−2k)³. Reflection kills orders 0, 2 and 4, so two integer zeros certify δ≥5. A square root from the quadratic alone is not a hit."
  },
  {
    "idea": "XOR of three centered elementary-symmetric products, searched as periodic binary masks.",
    "why": "For bounded widths a<b<c, one polynomial gcd tests infinitely many dimensions in a residue class. Small c is the useful starting regime because it controls both the number of masks and the polynomial degrees.",
    "compute": "Take 2≤a<b<c<m, n=2m>8192. At radius s≤c, let u_s be the XOR over w=a,b,c of the test that s≤w and m−w shares no set bit with either w+s or w−s. Set F(m±s)=u_s and zero elsewhere. The mask depends only on m modulo the least power of two greater than 2c. Discard empty masks. For j=0,2 form A_j(M)=Σ_{s=0}^c(2−1_{s=0})(−1)^s u_s s^j R_s(M), with R_s as in the five-weight search and s⁰=1. Multiply by ∏_{i=1}^c(M+i) and extract integer roots of the two numerators' gcd.",
    "progress_signal": "Keep only roots m in the mask's residue class and parameter range. Exact A₀(m)=A₂(m)=0 certifies δ≥4 by reflection. A constant gcd excludes that mask throughout its residue class; low degree over GF(2) alone does not count."
  },
  {
    "idea": "Six reflected residue pairs of even period: match three even offsets against three odd offsets.",
    "why": "Equal numbers of even and odd offsets remove the parity imbalance, but the remaining search costs cubic rather than quadratic time in the period. Start with the smallest allowed even periods.",
    "compute": "Take n=30t+4=2h with t≥273 and even √n≤m≤h. Compute C_j(r)=[x^r](2+x+x⁻¹)^j modulo x^m−1 for j=h−1,h. For 1≤r<m/2 form (C_h(r),C_{h−1}(r)). Hash sums of three distinct even-offset vectors and match sums of three distinct odd-offset vectors. Verify both coordinates over the integers, then select k−h≡±r mod m for the six matched offsets.",
    "progress_signal": "For each row j the centered order-2j forward difference is 2(−1)^j times the even-triple sum minus the odd-triple sum, with that factor applied to the whole difference. An exact match in both rows certifies δ≥4; equal parity counts or a modular collision do not."
  },
  {
    "idea": "Four superincreasing odd strides and their reflections at n=2^(12u+4)−2, u≥1.",
    "why": "This gives a structured 32-weight search and tests all permitted dimensions for fixed strides, but the gcd degree grows with their total width and only a sparse sequence of dimensions qualifies.",
    "compute": "Put m=n/2. Choose r≥1 and four positive odd strides, each after the first exceeding the sum of its predecessors. Let W be their sum and s_S each subset sum. Select weights m±(r+s_S), requiring r+W≤m. Define Q_s(M)=∏_{i=0}^{s−1}(M−r−i)/(M+r+i+1). For j=0,2 form Σ_S(−1)^|S|(r+s_S)^j Q_{s_S}(M). Clear the common denominator ∏_{i=1}^W(M+r+i) and extract integer roots of the two resulting polynomials' gcd.",
    "progress_signal": "A common root counts only if it has the required dimension and radius bounds. The two rational sums are then the normalized zeroth and second alternating moments; reflection kills the odd moments, certifying δ≥4. No such root is supplied."
  }
]
