```python
import itertools as it
import math
from collections import Counter
import numpy as np

# Batch all even-shift projections by their divided same-residue pairs.
# With n pairs there are 35-2n unpaired terms of distinct parity. Translate
# all 35 terms so the affine span of the divided pair sums becomes linear H.
# A block of l singles summing to zero modulo 2H can then be completed
# whenever the (10-l/2)-layer of divided pair sums fills H.

def insert(basis,x):
    while x:
        p = x.bit_length()-1
        if p not in basis:
            basis[p] = x
            return True
        x ^= basis[p]
    return False

cols = []
for c in it.permutations(range(1,16),4):
    piv = {}
    if all(insert(piv,x) for x in c):
        cols.append(c)
cols = np.array(cols,dtype=np.uint8)
linear = np.zeros((len(cols),16),dtype=np.uint8)
for j in range(4):
    k = 1 << j
    linear[:,k:2*k] = linear[:,:k] ^ cols[:,j,None]
aff = (linear[:,None,:] ^ np.arange(16,dtype=np.uint8)[None,:,None]).reshape(-1,16)
assert len(aff) == 322560
bit = np.array([1 << i for i in range(16)],dtype=np.uint16)

def images(group,U):
    v = np.zeros(len(group),dtype=np.uint16)
    for i in U:
        v |= bit[group[:,i]]
    return v

def tables(n):
    for d in range(n//2+1):
        seenD = set()
        for D in it.combinations(range(16),d):
            mask = sum(1 << x for x in D)
            if mask in seenD:
                continue
            o = images(aff,D)
            seenD.update(map(int,np.unique(o)))
            gd = aff[o == mask]
            seenS = set()
            for S in it.combinations(sorted(set(range(16))-set(D)),n-2*d):
                sm = sum(1 << x for x in S)
                if sm in seenS:
                    continue
                orb = np.unique(images(gd,S))
                seenS.update(map(int,orb))
                yield D,S,(len(aff)//len(gd))*len(orb)

def lifts(D,S):
    U = tuple(x for x in D for _ in range(2))+S
    n = len(U)
    basis = {}
    def add(row,e):
        while row and (p := row.bit_length()-1) in basis:
            v,f = basis[p]
            row ^= v
            e ^= f
        if row:
            basis[row.bit_length()-1] = row,e
        return bool(row) or e == 0
    # Double sites must yield both last bits; choose their indexed order.
    for j in range(len(D)):
        assert add(1 << (2*j),0) and add(1 << (2*j+1),1)
    # Affine shears of the last bit preserve both relevant even pair lengths.
    piv = {}
    for j,x in enumerate(S):
        if insert(piv,x|16):
            assert add(1 << (2*len(D)+j),0)
    for I in it.combinations(range(n),10):
        x = m = 0
        for i in I:
            x ^= U[i]
            m |= 1 << i
        if x == 0 and not add(m,1):
            return
    free = [j for j in range(n) if j not in basis]
    eq = sorted(basis.items())
    for z in range(1 << len(free)):
        t = sum(((z>>j)&1) << i for j,i in enumerate(free))
        for p,(row,e) in eq:
            t |= (e ^ ((t&row).bit_count()&1)) << p
        yield tuple(x+16*((t>>j)&1) for j,x in enumerate(U)), 1 << len(piv)

# Bitset permutation for translation in F_2^5, independently of lift solver.
LUT = [[[sum(1 << ((8*j+k)^x) for k in range(8) if b>>k&1)
         for b in range(256)] for j in range(4)] for x in range(32)]
def layers(B):
    dp = [1]+[0]*10
    for i,x in enumerate(B):
        a,b,c,d = LUT[x]
        for j in range(min(i+1,10),0,-1):
            v = dp[j-1]
            dp[j] |= a[v&255] | b[(v>>8)&255] | c[(v>>16)&255] | d[v>>24]
    return dp

def guaranteed(n,dim,dp):
    o = 35-2*n
    size = 1 << dim
    full = {l for l in range(4,21,2) if dp[10-l//2].bit_count() == size}
    if dim == 5:
        if o >= 9 and 4 in full:  # More index pairs than 31 nonzero sums.
            return "four singles"
        if any(o >= l+5 for l in full if l >= 6):
            return "Sidorenko singles"
    # G/(2H) = C4^(5-dim) + C2^dim. Append the length in C_m.
    # Among D=15-2*dim+m terms there is a nonempty zero sum in this
    # enlarged 2-group. Distinct parity forbids length 2.
    for m in (2,4,8,16):
        D = 15-2*dim+m
        if o >= D:
            possible = set(range(m,D+1,m))-{2}
            if possible and possible <= full:
                return "Davenport singles"
    return None

for n in range(14,7,-1):
    projected = valid = total = 0
    stats, residual = Counter(), Counter()
    examples = {}
    for D,S,w in tables(n):
        projected += w
        for B,mult in lifts(D,S):
            valid += 1
            total += w*mult
            piv = {}
            centered = tuple(x^B[0] for x in B)
            for x in centered:
                insert(piv,x)
            dim = len(piv)
            dp = layers(centered)
            assert len(set(B)) == n and not (dp[10]&1)
            reason = guaranteed(n,dim,dp)
            stats[reason or "residual"] += w*mult
            if reason is None:
                # Missing targets relative to the affine span, not the ambient space.
                key = dim,tuple((1<<dim)-dp[j].bit_count() for j in (8,7,6,5,4))
                residual[key] += w*mult
                examples.setdefault(key,B)
    assert projected == sum(math.comb(16,d)*math.comb(16-d,n-2*d)
                            for d in range(n//2+1))
    if n < 10:
        assert total == math.comb(32,n)
    if n in (12,13):
        assert total == {12:15929536+13888+8680,13:138880}[n]
    print("Pairs",n,"odd classes",35-2*n,"projected cap-two tables",projected,
          "normalized lifts checked",valid,"labelled squarefree sets avoiding 10",total,
          "disposition",dict(stats),flush=True)
    if residual:
        print("Residual profiles (dimension; holes at pair lengths 8,7,6,5,4):",
              len(residual),"largest:",[(key,w,examples[key])
              for key,w in residual.most_common(6)],flush=True)
```
