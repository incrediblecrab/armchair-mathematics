[
  {
    "idea": "Prune primitive steps at N=57 by antipodal pairs and prime-power divisors before enumerating roots.",
    "why": "These inexpensive tests eliminate entire proposed families. No counterexample is established; the reported evidence still favors equality.",
    "compute": "Let L be the diameter of 13 roots. For a remaining q>100000, L²≤56q, so the roots are distinct modulo q. If two sum to kq, the largest is at least q/2, giving L≤112. Then every (2x−kq)² is at most 224²<q and has the same residue modulo q. At most two roots are possible. Thus 13 distinct antipodal pairs are necessary, so R(q)≥32. Also, for each odd prime power z exactly dividing q=Bz, five roots in a 19-term block force three of the form w,w+zu,w+zv. Their index gaps i<j give B(uj−vi)=zuv(v−u). Hence B≤v³/4 and zv²<18B, so 16z³<18³B.",
    "progress_signal": "Discard all proposed primitive q=77ℓp: they have R=16. For q=840p^e with p>7, the second test forces p^e≤67, putting every survivor inside the reported q≤100000 sweep."
  },
  {
    "idea": "Exhaust an unbounded class of steps with a finite two-pair calculation.",
    "why": "If q=DH, D≥H and R(D)≤8, thirteen unit roots force two disjoint pairs that agree modulo D within each pair. This covers every product of five or six distinct odd primes by taking D to be the product of the largest three.",
    "compute": "Put r=D/H. A pair with index gap n and root gap kD has smaller root H·F(r), where F(r)=(n/k−kr)/2. Enumerate 1≤n≤56, 1≤k≤7 with k²r<n. For two pairs and a gap 1≤s≤55 between their smaller roots, solve F₂(r)²−F₁(r)²=sr exactly for rational r≥1 with both F values positive. Keep distinct offsets 0,n₁,s,s+n₂ spanning at most 56. In every containing 57-term window, test F₁(r)²+jr for rational squareness.",
    "progress_signal": "Thirteen hits give an integer certificate after clearing denominators by a common square; an empty search excludes this whole divisor class at N=57. Skip the proposed q=24pr with 151≤p<r even for general m: five roots force a repeat modulo pr, so their index span is at least pr/24>b₃₂=376, and the log already excludes m>32 for those steps."
  },
  {
    "idea": "Join repeated short gaps to search large factored steps across all unit square classes.",
    "why": "At N=57, two of the twelve consecutive index gaps must equal the same h≤5: otherwise their sum is at least 1+2+3+4+5+7·6=57. Factoring just five integers per step replaces a residue-class sweep and does not prescribe a mask.",
    "compute": "Start with q=120120prs for primes 17≤p<r<s≤97. For h=1,…,5, factor hq=uv with 0<u<v of equal parity and group x=(v−u)/2 by x² mod q. Join x<y in a group when k=(y²−x²)/q≤56−h. Test all windows starting at x²+jq for k+h−56≤j≤0. For q=24p₁p₂p₃p₄ with distinct primes in [31,61], reuse the join for remaining 5≤m≤128 at N=b_m: replace 5 by the least H≤m−1 with (H+1)(m−1−H/2)>N−1, and 56 by N−1.",
    "progress_signal": "Return (N,q,a) and the square indices only for a count ≥m, against exactly m−1. A miss exhausts the chosen step and target, not merely selected prime-sign patterns."
  },
  {
    "idea": "For the displayed mask, force divisors of the step and match its two unit gaps exactly.",
    "why": "The pairs at (2,3) and (35,36) determine the initial term once their lower squares are matched. This is cheaper than generating elliptic multiples and enforces a single progression from the outset.",
    "compute": "For M equal to the displayed mask, form F=8 times the product of odd primes p≤47 for which no c,d modulo p with d nonzero make every c+dM a square residue, including zero. The factor 8 is necessary: M covers all residues modulo 4, and adjacent primitive odd squares agree modulo 8. For remaining q=Fk, 1≤k≤1024, form H={((v−u)/2)² : uv=q, 0<u≤v, u≡v mod 2}. For h,h+33q in H, count squares in both (57,q,h−2q) and (57,−q,h+36q).",
    "progress_signal": "A count ≥13 is a certificate even if the winning indices differ from M. A miss excludes primitive realizations of M at the tested absolute steps, without a root-height cutoff."
  },
  {
    "idea": "Search affine images of root-gap templates, with a determinant bound instead of a slope cutoff.",
    "why": "One finite test covers all rational translations and dilations of each template. It already gives a sharp check on the near miss E={0,5,9,14,15}: its determinant gcd is 30, so every positive affine image has span at least 15·16/30=8, not the required span below 7.",
    "compute": "Start with five-offset templates E of width W≤32 containing 0,W and having gcd 1. Write roots up to scale as u+2ve for coprime positive u,v. Set C=gcd(ef(f−e): 0<e<f in E) and g=gcd(e(u+ve): e>0). Since gcd(g,v)=1, elimination gives g|C. Enumerate only W(u+vW)≤18C. The exact gcd step is G=4vg and span S=W(u+vW)/g. For each k≥1 with kS≤18, test every containing 57-term window at rational step G/k, multiplying all terms by k² before integer square tests. Apply the same determinant test directly to 13-root templates harvested from earlier modulus searches, using S≤56.",
    "progress_signal": "Thirteen hits certify a win. Testing G/k rather than just G matters: a five-root block can extend at a finer step even when it does not extend at its gcd step."
  },
  {
    "idea": "Test the mask's three equal-sum constraints at one rational parameter, with rank zero as a possible complete exclusion.",
    "why": "The sums 35, 46 and 57 each have three representations inside the mask. Their constraints must hold at shifts of the same center, something the separate positive-rank quadruple witnesses do not establish.",
    "compute": "Use D₃₅={35,31,9}, D₄₆={42,26,20}, D₅₇={51,31,13}, and w=46+2a/q. For each s compute a 2-descent rank bound on Y²=∏_{d∈D_s}(X−d²). A realization requires X=(w+s−46)² and every X−d² individually square. If a rank bound is zero, enumerate rational torsion and test both signs of √X. Otherwise search bounded rational points and their multiples, imposing all nine tests at the same w. For w≠46 reduce 2/(w−46)=u/v and test v(v+nu) at every n in M.",
    "progress_signal": "A full pass certifies (55,uv,v²): the mask ends at 54 and the benchmark has only 12 squares. Exhausted torsion on one rank-zero curve can rule out the mask; a bounded positive-rank miss cannot."
  },
  {
    "idea": "Merge the elliptic deformations into one four-anchor search, then test whole windows rather than insisting on one mask.",
    "why": "Odd multiples in a descent coset preserve four squares at a common slope. The near-miss and benchmark seeds can therefore generate new steps; recovering an already searched seed is not progress.",
    "compute": "For anchors {0,h,i,j}, put K=hij and use Y²=(X+K/h)(X+K/i)(X+K/j). Start with P=(0,K) for (h,i,j)=(1,2,4),(1,3,7),(2,3,10), and with the slope-24 point P=(36960,1540·4669) for (2,22,35). For odd multiples through 63, reduce X(kP)/K=u/v and skip zero slopes. For N=b_m, 13≤m≤20, try index dilations 1≤d≤(N−1)/j. Count squares in every containing window of d²v²+nduv, with starts dj−N+1 through 0. For a mask-only pass on (2,3,10), first discard k≡±3 or 5 modulo 10: index 13 fails modulo 17.",
    "progress_signal": "Record only an exact count ≥m with its integer progression. The mask sieve is valid for the mask-only pass, not for the unrestricted window search."
  },
  {
    "idea": "As a lower-priority N=70 search, solve the Gaussian-circle parameter exactly before extending the resulting quadruple.",
    "why": "This tests a narrower family, but integer polynomial roots exhaust its parameter without an arbitrary height cutoff. Both pairs come from the same circle and the same step.",
    "compute": "Form zσ=(1+i)∏_{j=0}³(2(t+j)+iσ_j) for σ_j=±1, with H=|zσ|² and Fσ=(Re zσ)²−(Im zσ)². Deduplicate up to sign. For nonproportional Fσ,Fτ and same-parity 0<h<k≤69, find all positive integer roots of kFτ=±hFσ. Keep positive integral q=|Fσ|/k, set A=(H−|Fσ|)/2, and count squares in (70,q,A+sq) for k−69≤s≤0.",
    "progress_signal": "Four circle-derived squares are only anchors. Fourteen verified squares certify a win because the benchmark's fourteenth is at index 70, just outside the window."
  }
]
