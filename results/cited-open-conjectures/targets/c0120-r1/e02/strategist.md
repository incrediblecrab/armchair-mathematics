[
  {
    "idea": "Test the second weight layer where two different deficit patterns provably contribute to the same coefficient. Use the A6 seed (a,b,c,d,e,f)=(02,24,04,46,06,68), direction c, and M=p17^m p35^(2m) p37^(m+1).",
    "why": "For w=(1,2,0,0,0,1), the cleared Ptolemy numerators (bcd)p35 and (bcef)p37 both have maximum weight 2. Choosing cd and acf gives deficits (2,0); choosing ad and c²f gives (1,1). Both choices give exactly ac²df. Thus the two mechanisms meet at an actual exponent, not merely on the same weight layer. Neither the face nor the first layer tests this interaction.",
    "compute": "For m=2,4,8, tag each numerator term by t raised to its deficit from that factor's maximum. Multiply modulo t³, keeping separate tables for one deficit-2 choice and two deficit-1 choices. Add the tables at t², restore the Laurent denominator, and group by (a,b,d,e,f) exponents. Since w_c=0, each resulting c-slice is a full-product slice.",
    "progress_signal": "Prioritize slices where the two tables have nonproportional coefficient sequences. Record a failure only from their sum: give m, the five fixed exponents, and either an exact triple with a_q²<a_(q−1)a_(q+1) or a strict valley between two larger entries."
  },
  {
    "idea": "Look for a failure hidden by binomial smoothing at a single endpoint flip. Flip 02 to 13 in the A5 fan (02,03,04,05,06), and test direction z=p03 in the resulting seed (13,03,04,05,06).",
    "why": "The exchange relation is p02·p13=1+z. Fix the exponents of (04,05,06), and let H(z) be the fan slice at p02 exponent −h, with h>0. The slice at p13 exponent h after the flip is exactly H(z)/(1+z)^h. The fan theorem controls H, but division can expose a coefficient inequality that convolution concealed.",
    "compute": "Use the compatible target triangulation (17,16,26,25,24). Enumerate positive multiplicities of total degree at most 12: only 792 products. Compute H by the fan formula for every occupied key, shift its lowest z exponent to zero, and perform exact polynomial division, requiring zero remainder. Scan every quotient with missing powers counted as zeros.",
    "progress_signal": "A decisive hit is a quotient with a negative log-concavity determinant or an internal zero between positive entries. Retain the five multiplicities, h, the three fixed exponents, and the offending quotient coefficients; multiplication back by (1+z)^h independently checks the extraction."
  },
  {
    "idea": "Glue two products on opposite sides of a separator diagonal. In the A9 seed (02,24,04,47,57,07,(7,9),(7,10),(7,11)), set s=p07 and test M=L·p08^(2k), where L=p16^r p36^t p35^h. No target diagonal crosses s.",
    "why": "The two sides share only s. Write (u,v,w)=(p(7,9),p(7,10),p(7,11)). Ptolemy gives p08=s/u+s/(uv)+s/(vw)+1/w. Fixing the three right exponents to (−k,−k,−k) forces the four term counts to be (i,k−i,i,k−i). The exact right contribution is therefore binom(2k,k)·s^k·Σ_i binom(k,i)² s^i. This gives a known non-binomial weighting of different left slices without expanding the rank-nine product.",
    "compute": "Take k=2,4,8 and positive r,t,h with r+t+h≤7. Expand only L by Ptolemy, retaining s. For each fixed exponent tuple of (02,24,04,57), tabulate L_(q,j) by the exponents of p47 and s. At total s exponent ℓ the full p47-slice is a_q=binom(2k,k)·Σ_(i=0)^k binom(k,i)² L_(q,ℓ−k−i). Test every occupied ℓ.",
    "progress_signal": "Look for two left columns j,j′ whose cross term 2L_(q,j)L_(q,j′)−L_(q−1,j)L_(q+1,j′)−L_(q−1,j′)L_(q+1,j) is negative even when each column passes separately. Only the exact weighted slice decides the test; retain (r,t,h,k), ℓ, the four fixed left exponents, and the failing coefficients."
  }
]
