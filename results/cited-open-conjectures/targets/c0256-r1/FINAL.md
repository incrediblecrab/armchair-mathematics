NO COUNTEREXAMPLE CONFIRMED: 9 epochs, 25 sandbox runs.

LOG:
The bound is true for every N=2ⁿ and sharp for n≥3. The stop claim checks out: the key is that each selected doubling pair a,2a forces A to overlap heavily with its translate by 3a. No report supplies a counterexample.

1. Parity. For N≥8, thin a hypothetical cube-free counterexample to m=5N/8+1 elements. Write M=N/2, let e,o count selected evens and odds, and put c=M−o. Repeated generators are allowed, so 0∉A. Each selected residue 2 mod 4 has two odd halves t. For each half, t or 3t must be missing, since B₃(t,t,t)={t,2t,3t}. Tripling permutes the odds, so at most 2c halves qualify. Thus at most c selected residues are 2 mod 4, and v=|A∩4G|≥e−c=N/8+1, where G=ℤ/Nℤ.

Since v>|4G|/2, there exist p,q,p+q∈A∩4G: for any selected p there, A∩4G meets its translate by −p. For every odd x, at least one of x,x+p,x+q,x+p+q is missing, or B₃(x,p,q) is present. Counting gives 4c≥M and e=m−M+c≥N/4+1. The v selected multiples of four have 2v halves in the even subgroup; at least e+2v−M≥3 of these halves are selected. Fix such an even a. No x,x+a,x+2a can all be selected, by B₃(x,a,a). Summing over odd x gives 3o≤2M=N, hence e≥m−N/3.

2. Forced overlaps. Let P={a∈A:2a∈A} and S={0}∪{±3a:a∈P}. The doubling preimage of A has size 2e, so |P|≥m+2e−N≥5N/24+3. Tripling is injective, hence |S|>3N/16. For each a∈P, every triple x,x+a,x+2a contains at most two selected entries. Its deficit from two, summed over x, is D=2N−3m. Whenever x∉A and x+3a∈A, the triple starting at x has deficit at least one: otherwise the triple starting at x+a is full. Thus d(3a)≤D for d(t)=|(A+t)∖A|, since the two directions of membership change have equal counts. By symmetry and subadditivity of d, every s∈S+S satisfies |Bₛ|≥m−2D=3N/8+7 for Bₛ=A∩(A−s). Moreover Bₛ contains an even element: its even overlap is at least 2e−M>0 for even s and e+o−M>0 for odd s.

3. Exclusion. A sum-free B⊆G containing an even element has size at most 3N/8. Quotient by the stabilizer of B+B; let the quotient have order r and let B occupy t cosets. Its image is disjoint from its sumset because B+B is a union of whole cosets. Kneser’s theorem gives 2t−1≤r−t. For r=1,2 the even element projects to zero, which is impossible in a sum-free image. For r=4 one gets t≤1; for r≥8 one gets t≤(r+1)/3≤3r/8. Now if s∈A, then Bₛ must be sum-free: x,y,x+y∈Bₛ would give B₃(s,x,y)⊆A. The forced overlap is too large, so (S+S)∩A=∅ and |S+S|<3N/8.

4. Contradiction. Let h be the order of the stabilizer H of S+S. If h≤N/8, then h divides 3N/8. Since |S+S| is a multiple of h, Kneser gives 2|S|−h≤|S+S|≤3N/8−h, contradicting |S|>3N/16. If h>N/8, then 8G⊆H⊆S+S, the last inclusion because 0∈S+S. But A meets 8G: it contains v>N/8 multiples of four and only N/8 of them lie outside 8G. This contradicts disjointness. For N=1,2, excluding zero suffices; for N=4, selecting all three nonzero residues gives B₃(1,1,1).

Sharpness certificate: take all residues 1,3,4,5,7 mod 8. The pullback has size 5N/8 and zero ordered cubes. Two even generators sum to 0 mod 8. With exactly one even generator, the odd pair must sum to 4, making the total 0. With three odd generators, all pair sums must be 4, forcing all three residues equal, but no odd residue doubles to 4 mod 8.

Earlier lift, sector, and tripling-word exclusions covered only restricted families; pairwise step compatibility did not certify a single common set. The uniform proof removes those limitations, so no further parameter search is needed.
