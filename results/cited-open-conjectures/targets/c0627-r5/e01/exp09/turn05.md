```python
from itertools import permutations, combinations, product
from functools import reduce
from operator import xor
from math import comb, prod
import numpy as np

# Close the two remaining split orbits from turn 4. In that branch the
# high basis is F, and 1 <= m < d=q/2, so every f_i has >= d copies.
# Start with the entire first closed block (length 5q-4). Remove d
# copies of each e_i in a support A, and add d copies of each f_j in J.
# This preserves length and sum if |A|=|J| and A=XOR(F_j mod 2 : j in J).
# If J contains neighboring indices, exchange one copy of each neighbor
# for one split term f_i+f_{i-1}. This preserves sum and shortens by one,
# giving exactly the required 5q-5 complement, without any padding.
shapes = [(1,2,4,11,25), (1,2,13,21,28)]
acts = list(permutations(range(5)))
for R in shapes:
    omitted = next(v for v in R if (reduce(xor,R)^v).bit_count() == 4)
    A = reduce(xor,R)^omitted
    count = 0
    for B in permutations(R):
        J = [j for j in range(5) if B[j] != omitted]
        assert len(J) == A.bit_count() == 4
        assert reduce(xor,(B[j] for j in J)) == A
        assert any(j-1 in J and j in J for j in range(1,5))
        count += 1
    print("orbit representative",R,"omit column",omitted,
          "standard support mask",A,"orderings certified",count)

# Check q=2 directly as well. For core size h, H[h] contains exactly
# the sums of h indexed terms from the two unclosed binary bases.
seen = set()
covered = [0,0]
partial_triangle = 0
for R in combinations(range(1,32),5):
    key = sum(1<<v for v in R)
    if key in seen:
        continue
    I = [0]*32
    for b in range(1,32):
        bit = b & -b
        I[b] = I[b^bit]^R[bit.bit_length()-1]
    if len(set(I)) != 32:
        continue
    orb = {sum(1 << sum(((v>>i)&1)<<p[i] for i in range(5)) for v in R)
           for p in acts}
    seen.update(orb)
    H = [0]*11
    for a in range(32):
        for b in range(32):
            H[a.bit_count()+b.bit_count()] |= 1<<(a^I[b])
    def hits(pads):
        for l,h in pads:
            for ce,cf in product(range(2),repeat=2):
                k = 5-l-ce-cf
                if k>=0 and H[k] >> (h^(31*ce)^(I[31]*cf)) & 1:
                    return True
        return False
    mult = 120*len(orb)
    assert hits([(l,0) for l in range(4)])
    covered[0] += mult
    if not hits([(0,0),(3,0)]):
        partial_triangle += mult
        for u,v in permutations(range(1,32),2):
            assert hits([(l,h) for l in (1,2) for h in (u,v,u^v)])
    covered[1] += mult
print("q=2 ordered bases certified (zeros, every triangle):",covered,
      "bases requiring partial-triangle check:",partial_triangle)
assert covered == [31*30*28*24*16]*2

# Rebuild the first turn-4 survivor, lift its f_i coordinates to their
# least residues at q=8, and independently count both layers by the
# paper's indexed definition, not just the exchange certificate.
q,m = 8,2
B = (4,2,1,11,25)
C = (3,4,6,10,18)
Z = (1,9,18,8,16)
low = {c:np.array([((c>>i)&1)+2*((z>>i)&1) for i in range(5)])
       for c,z in zip(C,Z)}
F = []
for j,b in enumerate(B):
    F.append(low[b].copy() if j==0 else (low[b^B[j-1]]-F[-1])%4)
F = np.array(F)
assert tuple(sum(int(x%2)<<i for i,x in enumerate(col)) for col in F)==B
D = F[1:]+F[:-1]
cap = np.array([q-1]+[q-1-m]*4)
eclose = np.ones(5,dtype=int)
fclose = (-cap@F-m*D.sum(axis=0))%q

J = [j for j in range(5) if B[j]!=2]
A = reduce(xor,(B[j] for j in J))
j = next(j for j in range(1,5) if j in J and j-1 in J)
x = np.array([q-1-(q//2)*((A>>i)&1) for i in range(5)])
t = np.array([(q//2)*(i in J) for i in range(5)])
t[j-1:j+1] -= 1
u = np.zeros(4,dtype=int)
u[j-1] = 1
assert np.all((0<=t)&(t<=cap)) and np.all(u<=m)
assert x.sum()+t.sum()+u.sum()+1 == 5*q-5
assert np.all((x+t@F+u@D+eclose)%q==0)
print("q=8,m=2 example F columns:",F.tolist())
print("complement counts (standard,F,adjacent), plus first closer:",
      x.tolist(),t.tolist(),u.tolist())

T = np.indices(tuple(cap+1)).reshape(5,-1).T
Y = T@F
base_len = T.sum(axis=1)
tw = np.ones(len(T),dtype=np.int64)
for j,c in enumerate(cap):
    tw *= np.array([comb(int(c),i) for i in range(c+1)])[T[:,j]]
ew = np.array([comb(q-1,i) for i in range(q)])
counts = {5*q-5:0,5*q:0}
for uu in product(range(m+1),repeat=4):
    u = np.array(uu)
    y = Y+u@D
    uw = prod(comb(m,int(i)) for i in u)
    for ce,cf in product(range(2),repeat=2):
        X = (-y-ce*eclose-cf*fclose)%q
        L = base_len+u.sum()+X.sum(axis=1)+ce+cf
        # Each entry is <= 35^6 * 10^4 < 2^63; totals use Python integers.
        ways = tw*ew[X].prod(axis=1)
        for target in counts:
            for p in range(4):
                counts[target] += (uw*comb(3,p)*
                                   sum(map(int,ways[L==target-p])))
assert counts[35]==counts[40]>0
print("exact indexed counts for this former core survivor:",counts)
```
