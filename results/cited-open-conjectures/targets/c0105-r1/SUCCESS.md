Verifier confirmed a counterexample.

CONSTRUCTION:
Use the deletion channel with received length n=64 and k=3. Compare y=(01)^16(10)^16 with a=(01)^32, where powers denote concatenated copies. For each w in {y,a}, enumerate every three-element subset D of positions 1 through 67 and every three-bit string b. Fill D with b in increasing position order and the complement with w in order; increment c_w[x] for the resulting 67-bit word x. Each pair (D,b) counts exactly one embedding, so c_w[x]=e(w,x) and sum_x c_w[x]=8*C(67,3)=383240. Form Q(w)=product of c_w[x]^c_w[x] over the nonzero counts.

VERIFIER:
VERDICT:
{"refutes":true,"reason":"At received length 64 with three deletions, y=(01)^16(10)^16 has strictly greater posterior entropy than the alternating word a=(01)^32. This refutes the alternating-maximizer conjecture, not the historical statement that the conjecture was proposed.","certificate":"Enumerating all nondecreasing triples of insertion gaps i,j,k and all eight bit triples counts each embedding once: its omitted positions are i,j+1,k+2 (zero-based). Both words have total embedding count Z=383240. The exact reduced ratio Q(y)/Q(a)=N/D is (3^28089 * 5^75 * 11^4158 * 13^65 * 17^4352 * 67^134)/(2^76566 * 43^258). The integer bit lengths are 77921 for N and 77966 for D, so N<D. Equation (3) gives H_D,3(y)-H_D,3(a)=log2(D/N)/383240>0."}

