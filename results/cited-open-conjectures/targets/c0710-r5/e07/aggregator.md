[
  {
    "idea": "Reconstruct a large prime-power factor from three roots with the same CRT sign.",
    "why": "This tests an entire modulus family at N=57 without an upper bound on q. Write q=PC, where P is an odd prime power and gcd(P,C)=1. Of 13 primitive roots, seven agree modulo P; three of those seven span at most 18 indices.",
    "compute": "Write the triple as x, x+kP, x+lP at offsets 0<i<j≤18. For C≤10000P enumerate 1≤k<l with l²≤10000j. Reduce the positive fraction (kj−li)/(kl(l−k)) to P/C; coprimality makes these the actual factors, not just proportional factors. Require PC>1000000 and x=(Ci−k²P)/(2k) to be a positive integer coprime to PC. Test x²+(s+n)PC for 0≤n≤56 and j−56≤s≤0. Start with C=120R, where R≤P is a power of a different prime greater than 5: l≤46 gives just 158355 combinations before filtering.",
    "progress_signal": "Return the start, step, and 13 index/root pairs against the benchmark's 12. An empty completed pass excludes its entire specified family at N=57. No counterexample is currently certified; the reported evidence favors the conjecture."
  },
  {
    "idea": "Use parity to finish the four-prime q=120d proposal without scanning, then test its nearby cofactors.",
    "why": "Let q=Cd with C even, gcd(C,d)=1, and d a product of four distinct primes greater than 5. If the root width Δ<2d, the 13 odd roots are distinct modulo d. Among the 16 possible residues they form at least five opposite pairs. Their sums are multiples of 2d in an interval of width less than 4d, so two pairs have the same sum kd. Their distinct index gaps g satisfy Cg=k(y−x), hence their squares agree modulo d. This is impossible: 1≤g≤56 and d≥17017>56²−1.",
    "compute": "Thus Δ≥2d. For first root x, Δ(2x+Δ)≤56Cd gives x≤14C−d. This already excludes C=120. Extend to C=120t for 1≤t≤16: d≤26880 leaves only 17017, 19019, 23023, 24871. For coprime C,d and each unit root 1≤x≤14C−d, count squares in x²+nCd for 0≤n≤56.",
    "progress_signal": "All t≤10 are excluded by the bound alone. For the remaining cases, 13 exact roots give a certificate; a negative finite scan excludes all 16 cofactor families at N=57."
  },
  {
    "idea": "Use one certified rational S-unit computation to cover arbitrary exponents on S={2,3,5,7,11}.",
    "why": "Every 13-hit window has a triple x<y<w at offsets 0<i<j≤9: six successive two-gap spans sum to at most 56. If q is S-supported, y−x, w−y, and w−x are S-units because they divide qi, q(j−i), and qj. This covers every starting residue, not just a=1.",
    "compute": "Enumerate all positive rational S-unit solutions u+v=1 with a certified solver, taking u=(y−x)/(w−x). For each i,j skip ju=i and compute z=(i−ju²)/(2(ju−i))=x/(w−x). Keep z>0. Reduce (2z+1)/(jz²)=q/B; for a primitive realization B=x² must be square. Keep S-supported q>1000000 and test B+(s+n)q for 0≤n≤56 and j−56≤s≤0.",
    "progress_signal": "A complete solution list followed by an empty window scan excludes this smooth-modulus family at N=57 without a height cutoff. A bounded list does not."
  },
  {
    "idea": "Merge the elliptic deformations of q=120 into one search preserving four individual squares.",
    "why": "The distinct seed shapes are {0,1,7,8}, {0,1,2,4}, and {0,4,11,15}. The first already gives step 1141586160 with roots 138209, 142279, 164599, 168031. These are inexpensive large-modulus seeds, but four roots are not a win.",
    "compute": "For shape {0,i,j,k} use E: y²=x(x+ik−ij)(x+jk−ij) and D=(x−ij)/(ijk). Enumerate R+2nT for |n|≤32. For the first shape use R=(7,56), T=(1,10); for the second use R=T=(2,8); for the third use R=T=(44+660·120/49,660·23·37·43/343). The coset preserves the three square classes, so 1+iD, 1+jD, 1+kD are rational squares. Skip poles and D=0. Reduce D=q/B; B is square since gcd(i,j,k)=1. Keep |q|>1000000. For (N,m)=(57,13),(70,14),(77,15),(92,16), count squares in B+(s+n)q for 0≤n<N and k+1−N≤s≤0.",
    "progress_signal": "Record (N,q,B+sq) and the m index/root pairs only if the count reaches m. The benchmark has exactly m−1 in each case; increasing point height alone is not progress."
  },
  {
    "idea": "Enumerate the 756 disjoint equal-gap shapes that collectively cover every 13-hit window.",
    "why": "Thirteen indices give 78 positive differences in [1,56]. Without a disjoint repetition, each repeated difference occurs only twice, around a midpoint. Two repetitions with the same midpoint themselves yield disjoint equal differences, so at most 11 excess occurrences are possible. Since 78>56+11, some four hits have offsets {0,g,d,d+g} with 0<g<d and d+g≤56.",
    "compute": "For each shape enumerate coprime r>s>0, first to r≤1024 and then to 4096. Sieve for H²=4d²r²s²+g²(r²−s²)² and verify by integer square root. Set z=(2drs+H)/(g(r²−s²)), u=sz−r, and δ=4rsz/g. The four roots up to sign are u, sz+r, rz−s, rz+s. For u≠0 reduce δ/u²=q/B and retain square B and q>1000000. Test all 57-term windows containing the four offsets. Calibration: (r,s,g,d)=(5,1,4,11) recovers roots 7,23,37,43 at step 120.",
    "progress_signal": "Count distinct normalized four-hit seeds and their best verified window counts. Thirteen hits certify a win; a negative run excludes only the tested increment-ratio range, not all 756 shapes."
  },
  {
    "idea": "Use forced primes from the 13-index set to construct slopes, then release the index pattern.",
    "why": "For S={0,5,14,16,17,18,24,27,28,35,43,47,50}, the residue counts modulo 3,5,7,11,13,17 are 3,5,7,7,9,10. Each exceeds the number of square residues, forcing each prime to divide q for a realization of S. Its three consecutive hits also force 8|q in a primitive progression. Thus 2042040|q is a motivated search class, not a requirement on every winner.",
    "compute": "Enumerate coprime u,v with v>0 and 2048<max(|u|,v)≤65536. Use CRT to put one of u,v,v−u,u−2v at zero modulo each of the six odd primes. Reduce 4uv(v−u)(u−2v)/(2v²−u²)²=q/B and retain nonzero q divisible by 2042040. The seed has square hits at 0,1,2. Test every 57-term window starting at B+sq for −54≤s≤0, without requiring the other ten hits to lie in S. Only for a separate full-S search, force additional primes p for which no nonconstant affine image of S lies in the squares modulo p.",
    "progress_signal": "A released window with 13 verified hits suffices even if S itself is never realized. Report normalized slopes and actual hit counts, not positive ranks or modular survivors."
  },
  {
    "idea": "Force six individual hits using the three index pairs with sum 52.",
    "why": "The pairs (5,47), (17,35), and (24,28) give a stronger seed than a single quadruple. The four additional square conditions reduce to divisors of just 77v² and 437v².",
    "compute": "For 1≤v≤100000 form L(K)={(e+f)/2 : ef=K, e,f>0, e≡f mod 2}. Find coprime u>21v with u−9v and u+9v in L(77v²), and u−21v and u+21v in L(437v²). Set q=2uv and a=u²+4v²−26q. Indeed a+(26±h)q=(u±hv)²−(h²−4)v² for h=2,9,21. Deduplicate by reduced a/q and test starts a+sq for −9≤s≤5.",
    "progress_signal": "A six-hit seed beyond the normalized cutoff is an exact intermediate result. Return a counterexample only if one containing 57-term window has at least 13 individual square terms."
  },
  {
    "idea": "Search prescribed Gaussian norms for repeated gaps at several benchmark lengths.",
    "why": "This complementary enumeration bounds the circle norm's factorization rather than the root-increment ratio. Two representations provide an exact common-modulus filter before any window scan.",
    "compute": "Use C=2∏p^e for p∈{5,13,17,29,37,41}, 0≤e≤2; a second batch uses C twice a product of four distinct primes congruent to 1 modulo 4 up to 499. Enumerate representations by Gaussian factorization. For u²+z²=v²+w²=C with u<v≤w<z, put δ=v²−u² and G=gcd(δ,w²−u²). For 5≤m≤32 and 1≤g<floor(m/2), retain integral q=δ/g dividing G with q>1000000 and gcd(u,q)=1. Put r=3m−1 for even m and 3m−2 otherwise, N=(r²−1)/24. Scan the N-term windows containing both endpoint squares only if (z²−u²)/q<N.",
    "progress_signal": "A certificate is a start, step, and m index/root pairs in that window against exactly m−1 benchmark hits. Deduplicate modulus/residue pairs across norms."
  },
  {
    "idea": "Enumerate middle squares supporting two symmetric triples with deviations in ratio 2:11.",
    "why": "The five offsets 5,14,16,18,27 share the square c² at index 16. Both outer pairs represent 2c², and matching deviations fixes a single q before counting any further hits. In a primitive realization c is odd and has no prime divisor congruent to 3 modulo 4.",
    "compute": "Enumerate c≤100000000 supported on primes congruent to 1 modulo 4. Use Gaussian factorization to list u²+v²=2c² with 0<u<c<v and store d=c²−u². Match 11d=2e among stored deviations. Set q=d/2=e/11, require q>1000000 and gcd(c,q)=1, and take a=c²−16q. Test the 57-term windows starting at a+sq for −29≤s≤5.",
    "progress_signal": "Record matched primitive centers and their best exact window counts. Five forced hits certify compatibility of the two triples; only 13 certify a counterexample."
  }
]
