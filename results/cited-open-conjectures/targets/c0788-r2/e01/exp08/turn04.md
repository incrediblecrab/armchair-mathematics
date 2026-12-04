```python
from itertools import combinations, permutations, product
from functools import lru_cache
import numpy as np

def spectrum(m, core):
    N = 2*m
    D = np.zeros((N+1,4,m,m), dtype=bool)
    D[0,0,0,0] = True
    for v,x,y in core:
        Q = D[:-1, np.arange(4)^v, :, :]
        D[1:] |= np.roll(Q, (x,y), axis=(2,3))
    return bool(D[N,0,0,0]), int(D[N-1].sum())

# m=3: test an enclosure of the family: arbitrary three points per label.
# A common affine change of the mod-3 coordinates puts the first triple
# on the standard line or standard triangle and preserves 6-point sums.
P = list(product(range(3),repeat=2))
T = list(combinations(range(9),3))
def plus(i,j):
    return 3*((i//3+j//3)%3)+(i%3+j%3)%3
def neg(i):
    return 3*((-i//3)%3)+(-i%3)%3 if i%3==0 else 3*((-(i//3))%3)+(-i%3)%3
assert all(plus(i,neg(i))==0 for i in range(9))
def bits(S):
    return sum(1<<x for x in set(S))
pairs = [tuple(plus(a,b) for a,b in combinations(t,2)) for t in T]
negpair = np.array([bits(map(neg,s)) for s in pairs])
sumpair = np.array([[bits(plus(a,b) for a in s for b in t) for t in pairs] for s in pairs])
# Six points can have label counts (2,2,2,0) or (3,1,1,1), up to permutation.
miss3 = (sumpair[:,:,None]&negpair[None,None,:])==0
for first in ((0,1,2),(0,1,3)):
    i = T.index(first)
    M = miss3[i]
    tail = np.argwhere(miss3 & M[:,:,None] & M[:,None,:] & M[None,:,:])
    free = fail = 0
    for j,k,h in tail:
        core = [(v,*P[z]) for v,t in enumerate((T[i],T[j],T[k],T[h])) for z in t]
        long,short = spectrum(3,core)
        if not long:
            free += 1
            fail += short != 36
    print("m=3 first",first,"balanced cores",len(T)**3,"survive even counts",len(tail),
          "6-zero-free cores",free,"of these without full 5-spectrum",fail,flush=True)

# p=5,7: finish the mixed case where the longer run has collinear steps.
# Quotient by that line. Its own occupancy widths summing to >=p-1 fill
# the whole line regardless of its four step scalars. In the shorter run,
# use EXACT projected index sums, including the offset binom(k,2).
def mixed(p):
    r = (p-1)//2
    def tuples(L):
        data = []
        for k in product(range(L+1),repeat=4):
            lab = 0
            for i,z in enumerate(k):
                if z%2: lab ^= i
            c = tuple((k[i]-k[3])%p for i in range(3))
            data.append((k,sum(k),lab,c,sum(z*(L-z) for z in k)))
        return data
    short,long = tuples(r),tuples(r+1)
    right = {}
    for k,n,v,c,w in long:
        if w>=p-1:
            right.setdefault((n,v),set()).add(c)
    scalperms = lambda q: min(tuple(sorted(t*x%p for x in q)) for t in range(1,p))
    # Every permutation of the four labels is affine over F_2^2 and hence
    # preserves zero label sum at even length.
    qs = sorted({scalperms((*s,-sum(s)%p)) for s in product(range(p),repeat=3)
                 if any(s)})
    Y = np.array(list(product(range(p),repeat=6)),dtype=np.int16)
    full = (1<<p)-1
    totalmiss = 0
    for q in qs:
        tests = {}
        for k,n,v,c,w in short:
            if (2*p-n,v) not in right: continue
            R = {0}
            for z,b in zip(k,q):
                lo = z*(z-1)//2
                R = {(a+b*t)%p for a in R for t in range(lo,lo+1+z*(r-z))}
            mask = bits((-a)%p for a in R)
            for d in right[2*p-n,v]:
                key = c+d
                tests[key] = tests.get(key,0)|mask
        A = Y
        for c,h in sorted(tests.items(),key=lambda z:-z[1].bit_count()):
            if h==full:
                A = A[:0]
                break
            residue = (A@np.array(c,dtype=np.int16))%p
            A = A[((h>>residue)&1)==0]
            if not len(A): break
        totalmiss += len(A)
        if len(A): print("mixed residual",p,q,len(A),A[0].tolist(),flush=True)
    print("p",p,"nonzero projected step orbits",len(qs),"height tables per orbit",p**6,
          "unresolved",totalmiss,flush=True)
for p in (5,7):
    mixed(p)

# Close the three unresolved parallel height tables from turn 2. They
# are distinct normalized tables, one for each pair {0,j} carrying +1.
# At each label the two disjoint bins then fill their common p-point line.
for p in (3,5,7,11,13,17,19):
    ans = []
    for j in (1,2,3):
        core = [(v,x,1 if v in (0,j) else p-1) for v in range(4) for x in range(p)]
        ans.append(spectrum(p,core))
    print("p",p,"three exceptional parallel tables: (long-zero, short-spectrum size)",ans,
          "group size",4*p*p,flush=True)
```
