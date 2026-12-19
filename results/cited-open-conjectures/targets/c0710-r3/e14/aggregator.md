[
  {
    "idea": "N=100: puncture the smallest active block to make the entire primitive r=14 case finite.",
    "why": "This covers the first factor count left open by the log and subsumes the separate denominator-3 scans. Let c be the smallest of the 14 blocks, counting the full 2-power when 16 divides q. After deleting c, the 13-coordinate lemma gives s=2uw/q=h/b in lowest terms, with b dividing c and h≤396b. The integral branch was already audited.",
    "compute": "For distinct pairs {0,d},{f,f+e} in [0,99], set A=4b²e²−h² and C=h²−4b²d². For b>1 both are nonzero. A positive reduced root R of AR²+4hb(d−e−2f)R+C=0 has numerator dividing |C| and denominator dividing |A|. Write hR/(2b)=m/n in lowest terms. Primitivity gives q | Q=4mn, so c¹⁴≤q≤8·396⁵b⁶ and c≤54. Also b≤3 is impossible: its upper bound is below 16 times the product of the odd primes through 43, the minimum 14-block modulus. Enumerate only prime-power denominators 4≤b≤54 and coprime h≤396b. Before looping over f, reject unless hbAC has at least 13 distinct odd prime factors. For each rational root count squares at starts (nd−m)²−jQ, 0≤j≤99−max(d,f+e).",
    "progress_signal": "A window with 17 indexed integer roots beats 16. Exhaustion without one raises the necessary factor count to 15. That exhaustion has not been reported; the present evidence favors equality, not unrestricted Q(100)=16."
  },
  {
    "idea": "N=57 and 222: reuse one complete rational S-unit list to search smooth primitive differences at all heights.",
    "why": "One computation covers both lengths and subsumes the smaller smooth-support proposal. A win forces a triple at offsets 0<i<j with j≤9 or j≤18, respectively. If q is supported on S={2,3,5,7,11,13,17}, the reduced root-increment ratio u/v and its complement are S-units: u divides iq, v divides jq, and v−u divides (j−i)q.",
    "compute": "Use a certified complete list of positive solutions u/v+(v−u)/v=1 on S. For each eligible i,j set E=ju−iv and F=iv²−ju²; require E,F>0. Reduce 4Euv(v−u)/F²=c/d. Keep c supported on S and d a square. The primitive triple starts at d with difference c. Skip the reported contiguous range for each N, then count squares in every window starting at d−tc, 0≤t≤N−1−j.",
    "progress_signal": "The control (i,j,u,v)=(1,3,5,9) recovers 1+120n. A win needs 13 roots at 57 or 25 at 222. A complete negative result excludes that support with unrestricted exponents; a height-truncated S-unit list does not."
  },
  {
    "idea": "N=70: enumerate cancelling cross-ratios on the forced short four-hit block.",
    "why": "This is a low-cost test independent of the excluded isogeny join. For primitive q=8P with P odd, write each root difference as 2A_uv h_uv, where A_uv contains the odd blocks on which the two signs agree. Then h_uv divides 2(v−u). If A_0i A_jk=A_0j A_ik, the modulus cancels from the cross-ratio.",
    "compute": "Enumerate 0<i<j<k≤17 and c=h_0i h_jk/(h_0j h_ik) in (0,1) from those divisor lists. Solve k(1−cT)²=(1−c)(j−ciT²) over the rationals. Keep T>1, j>iT and z=(iT²−j)/(2(j−iT))>0. Reduce (2z+1)/(iz²)=L/D. Count squares in D²+nLD over every 70-term window with start offset k−69 through 0.",
    "progress_signal": "The control (i,j,k,c,T)=(2,5,7,1/5,5/3) recovers slope 24. Fourteen indexed roots beat 13; a negative result covers only the cancellation family."
  },
  {
    "idea": "N=57: intersect the existing cuts before solving any more five-hit curves.",
    "why": "Removing historical overlap is cheaper than a new descent. Every surviving 13-set has a five-hit block of span at most 18. A single bielliptic construction handles arbitrary such blocks and consolidates the separate near-miss seed searches.",
    "compute": "Recover the 115 patterns and intersect the cuts at placement level, including translations and reflections. Rank recurring surviving blocks {0,e,i,j,k} by the number of placements they cover. Set t=x_e/x_0 and F(Z)=∏_{n=i,j,k}(1+n(Z−1)/e). Screen the ranks of Y²=F(Z) and V²=ZF(Z), and use the full pattern to find forced prime disks. Prioritize certified rank-(1,1) cases for a height equation and auxiliary Mordell–Weil sieve. For recovered t=u/v>1, test the original squares in every window containing the block using first term e²v² and difference e(u²−v²).",
    "progress_signal": "Report newly eliminated placements after overlap, not raw curve counts. For a win, one reconstructed window must contain 13 roots versus 12. Neither separate quotient points nor an unresolved disk settles a pattern."
  },
  {
    "idea": "N=57: reconstruct from a four-edge cycle when one nonconstant sign pattern is absent.",
    "why": "Thirteen hits force four consecutive hits of span D≤14. If a nonconstant column pattern is missing up to reversal, choose sums on cycle edges where its signs agree and differences elsewhere. Every actual column covers at least two edges. Thus K=4·product(edges)/q² is an integer with 1≤K≤16D². This can work even when no two edges cover q.",
    "compute": "For each remaining block (0,i,j,D), put r_n=√(z+n), with z the first square divided by q. Form the norm of 16·∏cycle(r_u+r_v)²−K² over root-sign changes. Squaring lets one norm handle all candidate cuts: vertex sign changes turn the required sums into differences. Specialize at each eligible integer K and find all positive rational roots z=h/l. Count squares in h²+n·hl in every 57-term window with start offset D−56 through 0.",
    "progress_signal": "The benchmark block (0,1,2,5) must recover z=1/24 at K=15. Thirteen verified roots beat 12; exhaustion excludes only the missing-pattern branch."
  },
  {
    "idea": "N=70: solve backwards for two separated copies of the seed {0,1,3,7}.",
    "why": "This inexpensive division-polynomial search constructs eight candidate hits on one curve. It does not require the non-isomorphic isogeny partner ruled out in the log.",
    "compute": "On E: Y²=(z+21)(z+7)(z+3), compute L_k(z)=x([k]P) for k=3,5,7. For c≥1, s>7 and 57≤s+7c≤69, factor the numerator of L_k(z)−21cz/(21+sz) over the rationals. For positive nonpole roots write z/21=h/b and take A=b², Q=hb. Check all eight indices in I and s+cI individually, then test every 70-term window containing them.",
    "progress_signal": "Fourteen indexed roots beat 13. Exhaustion covers the chosen multiplication relations without a point-height cutoff, not every realization of the two seeds."
  },
  {
    "idea": "N=77: recover an unspecified prime power from a forced short triple by factoring integers.",
    "why": "With D equal to 8 times the product of the primes from 5 through 47, this tests the whole family q=DP for odd prime powers P coprime to D, rather than one modulus at a time. Fifteen hits force a triple at 0<d<n≤10.",
    "compute": "For roots x,y,z at offsets 0,d,n, one of y±x contains P and the other is a divisor c of Dd. Put E=Dd/c. Enumerate signed factor pairs U,V of 4c²n(d−n), using (2dz)²−[dEP+c(2n−d)]²=UV. Recover P=[(V−U)/2−c(2n−d)]/(dE). Keep only integral prime powers of the required kind, verify x²=(EP−c)²/4 and the triple, then test all starts x²−bDP for 0≤b≤76−n.",
    "progress_signal": "Fifteen indexed roots beat 14. Exhausting the divisor lists excludes the entire specified primitive family at 77 without an upper bound on P."
  },
  {
    "idea": "N=100 and 222: exhaust selected large moduli by lattices of nearby root gaps.",
    "why": "These searches avoid enumerating starting residues and include period-crossing windows. They cost more than the short-block rational reconstructions but give a definitive answer for each tested modulus.",
    "compute": "At 100 start with q=8 times the product of the odd primes through 53. Assign each odd block to A,B or C and enumerate positive U,V with A|U, B|V, C|(U+V), 256(U+V)²≤99q. Recover x=dq/(4U)−U for 1≤d≤98 and verify the roots x,x+2U,x+2U+2V. At 222 take q=8D, with D the product over odd primes p≤23 of the least p-power ≥2^k, 10≤k≤16. For CRT roots c_j²=1 mod D enumerate ordered positive offsets δ in Dℤ³+ℤ(c₁−1,c₂−1,c₃−1) with 64δ₃²≤221q. Recover x=(dq−δ₃²)/(2δ₃) for 1≤d≤221. In both tests require primitive integral roots, verify the congruences modulo the full q, and count every feasible placement.",
    "progress_signal": "One exhausted modulus excludes every primitive start for that q. A counterexample needs 17 indexed roots at 100 or 25 at 222."
  },
  {
    "idea": "N=100: choose elliptic multiples by reduction orders so the primitive difference has at least 14 odd prime factors.",
    "why": "This merges the two order-sieve proposals. Odd multiples preserve the four seed squareclasses; reduction to ±G forces a selected good prime into the slope numerator. It searches beyond the logged factor cutoff by construction, although only four hits are guaranteed.",
    "compute": "Use E₁: Y²=(X+8)(X+4)(X+2), G₁=(0,8), λ=X/8, and E₂: Y²=z(z+66)(z−3), G₂=(−33,198), λ=−(z+33)/(12z). Compute orders o_p at good primes 5≤p≤251, omitting slope poles. In a finite first pass take odd 2049<k≤65535 with o_p dividing k−1 or k+1 at ≥14 distinct primes. Apply auxiliary square-residue masks before constructing large rational coordinates. For a surviving nonzero λ=A/B in lowest terms, B is square. Count B+nA over every 100-term window containing the seed {0,1,2,4} or {0,1,12,24}, respectively.",
    "progress_signal": "The first curve at 3G gives λ=120/49 as a control. Only 17 indexed integer roots beat 16; forcing prime factors or exhausting the multiplier box is not a family exclusion."
  },
  {
    "idea": "N=100: search rational rotations of two equal-sum pairs, after filtering their prime support.",
    "why": "Seventeen hits force four indices of the form 0,i,D−i,D after translation. Without such a quadruple, a repeated difference can occur only in a three-term progression, with at most one repetition per midpoint; 136 pairs on 99 possible differences exceed that allowance. Every odd block of primitive q divides a leg of the associated rational rotation. The parameter box is large, so this ranks below the exhaustive block tests.",
    "compute": "Generate primitive Pythagorean triples (U,V,H) from coprime opposite-parity parameters 0<l<h≤100000, allowing signed and interchanged legs. Retain ω_odd(UV)≥13. For 1≤2i<D≤99 solve D(U−Vt)²=H²(D−i+it²) for rational t=M/L>1. Set A=D²L², Q=D(M²−L²), and count all 100-term windows starting at A−bQ for 0≤b≤99−D.",
    "progress_signal": "Before the prime filter, (U,V,H)=(12,−5,13), (i,D)=(4,15) must recover 49+120n up to square scaling. A win needs 17 indexed roots; a negative result covers only the rotation box."
  }
]
