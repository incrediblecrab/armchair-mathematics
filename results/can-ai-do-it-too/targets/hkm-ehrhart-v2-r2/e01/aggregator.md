[
  {
    "idea": "Disprove both parts with the 65-vertex graph of type (2^24,1^17), where exponents count parts.",
    "why": "Write H_{d,r} for the Ehrhart polynomial of K_{d+1} minus r disjoint edges, and F_{d,r}(x)=i^(−d)H_{d,r}((−1+ix)/2). If all Ehrhart roots lie on R, then F is real-rooted and F′²−FF″≥0 everywhere on the real axis. One rational evaluation suffices to contradict this.",
    "compute": "At dilation k, a vector of positive mass p≤k is excluded precisely when a deleted pair has absolute mass >k: Hall matching routes all but the excess directly, and the excess takes two edges. At most one pair violates the bound. Fixing its orientation leaves an arbitrary exterior vector of ℓ¹-norm ≤2p−k−1, which determines both endpoints. Summing gives Ehrhart-series loss 2t(1+t)^(d−2)/(1−t)^(d+1) per pair. Thus H_{d,r}=A_d−(r/2)(C_d−C_{d−2}), with A,C the complete-graph and cross-polytope polynomials. To evaluate after rotation, work in Q[u]/(u³) with x=1+u. For p=1,2 set B_{p,0}=1, B_{p,1}=x; at step j set h=(j−1)/j and B_{p,j}=(1−h^p)xB_{p,j−1}−h^p B_{p,j−2}. Examples 3.3 and 3.5 then give F_{d,r}=B_{2,d}−(r/2)(B_{1,d}+B_{1,d−2}).",
    "progress_signal": "Write F_{64,24}(1+u)=a+bu+cu² modulo u³. The exact certificate is floor(512(b²−2ac))=−2. Hence F′(1)²−F(1)F″(1)<0, refuting (i). The same graph cannot R-interlace its prescribed deletion (2^23,1^18), refuting (ii) by Definition 2.2."
  },
  {
    "idea": "Refute (ii) directly with the smaller deletion pair (2^19,1^13) and (2^18,1^14).",
    "why": "For real polynomials f,g of consecutive degrees with positive leading coefficients, weak interlacing requires W=f′g−fg′≥0 on the real axis. After cancellation, g/f has nonnegative residues at its poles; common factors multiply W by a square. Thus a negative W is decisive even when ties are allowed.",
    "compute": "Use the same recurrence with x=1+u modulo u². Set f=F_{50,19} and g=F_{49,18}; these are exactly the 51-vertex graph and its largest-part deletion. Read off each value and first derivative at 1. This needs only 50 recurrence steps. At fixed dimension and probe, W is quadratic in the matching size, so the other proposed matching scans use the same test.",
    "progress_signal": "The exact certificate is floor(2048(f′(1)g(1)−f(1)g′(1)))=−2. This contradicts interlacing without needing to determine either polynomial’s individual root count."
  },
  {
    "idea": "Give a uniform counterexample family by a log-concavity bound: take d=2^(8m), m≥6, and the graph (2^(d/2),1).",
    "why": "For even d, roots on R would make H a positive constant times a product of factors y+b², where y=(s+1/2)². Hence log H is concave in y. Its tangent at s=0 gives H(−1/4)≤exp(−3H′(0)/16). This one evaluation replaces the larger three-point concavity examples.",
    "compute": "The matching formula gives H′(0)=2∑_{j=1}^d 1/j−d/(2(d−1))≥2 log d−1, so the necessary upper bound is H(−1/4)<2d^(−3/8). For the opposite bound put c_j=C_j(−1/4). Their generating function is (1−z²)^(−1/4)(1−z)^(−1/2), giving c_{2k+1}≤c_{2k}. Convolution gives c_{2k}≥[binom(4k,2k)/4^(2k)]∏_{j=1}^k(1+1/(4j))≥(k+1)^(1/4)/(2√(2k)). Since A_d(−1/4)>0, the recurrence gives H(−1/4)=A_d(−1/4)+(c_{d−2}−c_{d−1}/2)/4>d^(−1/4)/32.",
    "progress_signal": "At m=6, the rational threshold is exactly 2^(−17): the Ehrhart lower bound is strictly above it, while roots on R require a value strictly below it. The contradiction persists for every m≥6 without iterating to degree d."
  },
  {
    "idea": "Use only derivatives at the integer dilation zero for the graph with 5,000 pairs and one singleton.",
    "why": "Set W=2(log H)‴(0)+9H′(0). For each putative root ρ on R, write z=−1/ρ and a=Re(z). Then |z|²=2a, and its contribution to W after taking real parts is 4Re(z³)+9a=a(4a−3)²≥0. This gives an independent necessary inequality.",
    "compute": "Set d=10000 and r=5000. Evaluate H=A_d−(r/2)(C_d−C_{d−2}) modulo s⁴. Use the B recurrence above with x=1+2s and a plus sign before h^p B_{p,j−2}, since this evaluation is unrotated. If H=1+vs+ws²+ts³ modulo s⁴, compute the rational number W=12t−12vw+4v³+9v.",
    "progress_signal": "The exact comparison is −60<W<−30, contradicting W≥0. This needs 10,000 recurrence steps but only four coefficients per polynomial."
  },
  {
    "idea": "Test a different family, K_{n,n,1} and its largest-part deletion K_{n−1,n,1}, starting at n=5.",
    "why": "This retains the singleton and tests graphs outside the deleted-matching family. It is an exact search proposal, not an established counterexample.",
    "compute": "For K_{a,b,1} set d=a+b. The orthant decomposition gives h*(t)=∑_j binom(a,j)binom(b,j)binom(2j,j)t^j(1+t)^(d−2j). Form H(s)=∑_k [t^k]h*(t) binom(s+d−k,d), then rotate to F(x)=i^(−d)H((−1+ix)/2). Use square-free factorization and rational Sturm counts for both graphs. If both real-root counts are full, isolate the roots of their product and label them by factor and multiplicity.",
    "progress_signal": "A real-root count below the degree certifies failure of (i). Otherwise, disjoint rational isolating intervals with Sturm counts can certify a violation of the ordering in Definition 2.2; a shared root alone is not a violation."
  }
]
