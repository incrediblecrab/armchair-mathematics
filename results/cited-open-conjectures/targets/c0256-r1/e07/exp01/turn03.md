```python
from itertools import product

N, M, w = 1024, 512, 641
orders = [1 << i for i in range(11)]
D = 2*N - 3*w

# Use the common-mask requirement directly on the reconstructed A.
# P={a in A: 2a in A} includes the even forced steps 2k as well as
# selected odd halves of 2k for k in E. Every a in P is active on A:
# an A-progression x,x+a,x+2a would complete B_3(x,a,a).
# For four successive bits along a, charge a positive 3-shift to the
# nonnegative slack of the first triple. The sum of its slacks is D.
for a,b,c,d in product(range(2), repeat=4):
    if a+b+c <= 2 and b+c+d <= 2:
        assert max(0, d-a) <= 2-a-b-c

# If s in A then B=A intersect (A-s) is sum-free: x,y,x+y in B
# give precisely the seven required entries of B_3(s,x,y).
# Bound a sum-free B containing an even element. If H=stab(B+B)
# has index m, the occupied H-cosets give a sum-free set of t cosets
# and Kneser gives 2t-1 <= m-t. Index 1 is impossible and index 2
# would put B entirely in the odd coset.
sf = [(m, ((m+1)//3)*(N//m)) for m in orders if m >= 4]
Bmax = max(v for _,v in sf)
assert Bmax == 384
print("sum-free even-containing B, (quotient order, upper bound):", sf)
print("D =", D, "minimum overlap for a sum of two signed triple shifts =",
      w-2*D, ">", Bmax)

# S={0} union {+3a,-3a:a in P}. Subadditivity gives
# |A intersect (A-s)| >= w-2D for ALL s in S+S. For each split,
# this intersection contains an even element for every s, by parity
# pigeonhole. Hence (S+S) intersect A is empty.
print("o e |P|>= |S|>= even_witness(even_s,odd_s) "
      "A_multiples_of_8>= Kneser_min_if_h<=64 complement")
for o in range(321,329):
    e = w-o
    parity_hit = (2*e-M, e+o-M)
    assert min(parity_hit)>0 and w-2*D>Bmax
    p = w + 2*e - N  # exactly 2e preimages of A under doubling
    s0 = 1+p         # 3 is a unit, and 0 not in A

    # Each selected 2k with k odd has two odd halves t. For each half,
    # t or 3t is omitted, else B_3(t,t,t) occurs. The union of the
    # omitted odds and their inverse triples has size <=2(M-o).
    # Thus at most M-o selected even residues are 2 mod 4.
    div4 = e-(M-o)
    div8 = div4-N//8
    assert div8>0

    # Auditable exhaustion of every possible stabilizer order h of 2S.
    # H subset 2S since 0 in S; h>=128 would include all multiples of 8.
    # For smaller h, use |2S| >= 2|S+H|-h with integer coset rounding.
    lower = []
    rejected = []
    for h in orders:
        if h>=128:
            assert N % h == 0 and 8 % (N//h) == 0 and div8>0
            rejected.append((h,"occupied subgroup"))
        else:
            lo = (2*((s0+h-1)//h)-1)*h
            lower.append(lo)
            assert lo > N-w
            rejected.append((h,lo))
    assert len(rejected)==11
    print(o,e,p,s0,parity_hit,div8,min(lower),N-w)
print("All eight common-mask splits infeasible; no step-set enumeration or SAT timeout used.")
```
