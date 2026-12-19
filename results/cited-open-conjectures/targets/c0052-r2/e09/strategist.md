[
  {
    "idea": "A complex pair may occur at an intermediate size of one interior block in the first cubic case. Take profiles (U,r,V), with U in {(2,3),(3,2)}, V in {(1,4),(2,3),(3,2),(4,1)}, r ≥ 2, and i = floor((r+10)/2)−6.",
    "why": "Here d=6, so a negative cubic gamma discriminant detects a complex pair without requiring a common separator across profiles. Varying an interior block changes both its insertion and the prefix size seen by the suffix. A finite interval of failure could therefore be missed by small-size tests and large-r limits alike.",
    "compute": "Set K=6+(r mod 2) and use the logged insertion columns truncated at k≤K. Enumerate r<3K+2 directly. Above that bound, expand each (1−a²) denominator by binomials: the variable-block extraction index r−j is at least 2K+2, past all numerator degrees. Thus the four gamma coefficients are polynomials in r on each parity class; the fixed suffix preserves polynomiality. Isolate the real roots of the discriminant exactly and test its negative intervals for integers of the required parity. Check any degree drops separately.",
    "progress_signal": "One admissible integer in a negative interval gives a concrete candidate: expand P_i and report the whole-line Sturm count of P_i/gcd(P_i,P_i′) against its degree. If no integer qualifies and the lower-degree cases pass, all eight families are excluded for every r."
  },
  {
    "idea": "Test the rare boundary row i=0 at odd total size for p consecutive singleton parts followed by one large part r. Use 8≤p≤24 and r near p/2, p, 2p, and 4p.",
    "why": "At odd N, ee is even, so this row requires every even-level vertex, including the root, to have odd outdegree. The singleton prefix and the final monochromatic forest must meet that constraint jointly. Varying their size ratio tests a boundary regime that the N=120 interior-row sweep omitted.",
    "compute": "For each ratio take the floor and increase r by one if needed to make p+r odd. Build the singleton prefix once as F_p=D^p x, where D=yz∂x+xz∂y+xy∂z. Extract only the required face: at x=0,z=1 put B=(y+a)/(1−a²), C=(1+ay)/(1−a²), and solve a=u²BC with zero constant term through order r. Then [u^r]F_p(uBC,B,C)=y P_0(y²). Exact integer evaluations at d+1 distinct positive y recover the row by interpolation, with d=(p+r−1)/2.",
    "progress_signal": "A whole-line Sturm deficit for the squarefree interpolated row gives the explicit singleton-prefix length, final multiplicity, and certificate. Full counts instead exclude the specified ratio grid under the exact no-even-level-leaf constraint."
  },
  {
    "idea": "Look for accumulated block-order effects in words of eight or nine cells, each independently chosen as (2,5) or (5,2). Test d=12 through 20 at both lengths.",
    "why": "The two cells have identical action on transitions that stay at k. In the basis (y+z)^(2k−2h)(y−z)^(2h), a size-r block acts on that diagonal by the scalar [a^r](1−a)^(−2k+2h)(1+a)^(−2h), so the two factors commute there. Only transitions that raise k can distinguish the orientations. Repeated reversals isolate whether those order effects can destroy real-rootedness while the unordered block sizes and all cell-boundary sizes stay fixed.",
    "compute": "Traverse the binary prefix tree once with exact insertion columns truncated at k≤21. At depths eight and nine, N is 56 and 63 respectively; extract i=floor(N/2)−d. This gives 768 profiles and nine rows per profile, each of gamma degree at most ten. Count the distinct real roots of each squarefree gamma polynomial by Sturm rather than testing a shared sign grid.",
    "progress_signal": "On the first gamma deficit, retain the ordered cell word, expand its exact P_i, and certify the whole-line Sturm deficit on the squarefree row itself. Full counts exclude all 6,912 tested rows, including every ordering in this cell family at both depths."
  }
]
