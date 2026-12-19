```python
from itertools import product
from collections import Counter
import numpy as np

# R_r = F3[X]/(X^r-1). Removing a common factor of f,g is valid
# whenever fg is a unit. Independent monomial shifts leave each cyclic
# list unchanged (rotate the whole sequence to put the g-mark back).
# Normalize g(0)=1 and include both possible signs of f.
def trim(p):
    p = tuple(p)
    while p and not p[-1]:
        p = p[:-1]
    return p

def coprime(p,q):
    while q:
        while p and len(p)>=len(q):
            a = p[-1]*q[-1] % 3
            k = len(p)-len(q)
            p = trim(p[:k]+tuple((v-a*w)%3 for v,w in zip(p[k:],q)))
        p,q = q,p
    return len(p)==1

polys = sorted({trim(p) for p in product(range(3),repeat=5)
                if p[0] and sum(p)%3})
pairs = [(f,g) for f in polys for g in polys if g[0]==1 and coprime(f,g)]
print("normalized ordered coprime pairs by max degree:",
      dict(sorted(Counter(max(len(f),len(g))-1 for f,g in pairs).items())))

# Masks of attainable indexed lengths for one atom:
# W=A+(1+X)B, with A_i,B_i in {0,1}, 0<=i<w.
# Polynomial identities before reduction are sufficient for EVERY r>=w.
def atom_masks(w):
    ids = np.arange(3**(w+1),dtype=np.int32)
    a = np.ones(ids.size,dtype=np.uint32)
    b = np.zeros_like(a)
    for i in range(w):
        x = ids//(3**i)%3
        v = (a*(x==0)) | ((a<<1)*(x==1)) | (b*(x==1)) | ((b<<1)*(x==2))
        z = ((a<<1)*(x==1)) | ((a<<2)*(x==2)) | ((b<<1)*(x==2)) | ((b<<2)*(x==0))
        a,b = v,z
    last = ids//3**w
    return (a*(last==0)) | (b*(last==1))

def scan(w,pending):
    masks = atom_masks(w)
    unresolved = []
    stats = Counter()
    for d in sorted({max(len(f),len(g))-1 for f,g in pending}):
        group = [(f,g) for f,g in pending if max(len(f),len(g))==d+1]
        factors = {u for pair in group for u in pair}
        n = w-d+1
        ids = np.arange(3**n,dtype=np.int32)
        digits = [ids//3**i%3 for i in range(n)]
        tab = {}
        for u in factors:
            k = np.zeros(ids.size,dtype=np.int32)
            for i in range(n+len(u)-1):
                coef = sum(v*digits[i-j] for j,v in enumerate(u) if 0<=i-j<n)
                k += (coef%3)*3**i
            x,y = k%3,k//3%3
            hi = k-x-3*y
            kp = hi+(x+1)%3+3*((y-1)%3)
            km = hi+(x-1)%3+3*((y+1)%3)
            tab[u] = (masks[k], masks[kp]|masks[km])
        for f,g in group:
            P, Pmark = tab[f]
            Q = tab[g][0]
            # Start from all g-terms (2r terms, sum zero), delete a
            # representation of P and add one of Q. Can reverse roles.
            # gP=fQ when P=f*t, Q=g*t.
            un = bool(np.any(P & ((Q<<1)|(Q>>1))))
            # With mark, equal lengths suffice and P=f*t +/- (1-X);
            # the sign corresponds to which species was initially full.
            ma = bool(np.any(Pmark & Q))
            stats[un,ma]+=1
            if not(un or ma):
                unresolved.append((f,g))
    print("window",w,"tested",len(pending),"unmarked/marked certificates",dict(stats),
          "unresolved",len(unresolved),unresolved[:12],flush=True)
    return unresolved

bad7 = scan(7,pairs)
if bad7:
    bad10 = scan(10,bad7)

# The five scalar exceptions are site permutations of independent
# coordinate multisets. Verify the needed local support directly.
for w in [(0,0,1,1),(1,1,2,2)]:
    support = sorted({sum(x*y for x,y in zip(m,w))%3
                      for m in product(range(2),repeat=4) if sum(m)==2})
    print("rearranged scalar coordinate:",w,"two-term sums:",support)
```
