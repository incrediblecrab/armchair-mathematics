```python
from itertools import product
from functools import lru_cache
from collections import Counter

q = 4

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def minimal(seq):
    keep = []
    for z in sorted(set(seq), key=lambda x: (sum(a.bit_count() for a in x), x)):
        if not any(all((a & b) == a for a,b in zip(w,z)) for w in keep):
            keep.append(z)
    return keep

def univ(n):
    reps = {}
    for cap in product(range(q), repeat=4):
        if sum(cap) != n:
            continue
        layers = [set() for _ in range(n//q+1)]
        for a,b,c,d in product(*(range(v+1) for v in cap)):
            s = a+b+c+d
            if s%q == 0:
                layers[(n-s)//q].add(((b+d)%q,(c+d)%q))
        reps.setdefault(tuple(tuple(sorted(x)) for x in layers), cap)
    return reps

def tables(d):
    pts = list(product(range(q), repeat=d))
    ix = {v:i for i,v in enumerate(pts)}
    add = [[ix[tuple((a+b)%q for a,b in zip(u,v))] for v in pts] for u in pts]
    scale = [[ix[tuple(k*a%q for a in u)] for u in pts] for k in range(q)]
    tors = {i:sum((v//2)<<j for j,v in enumerate(p)) for i,p in enumerate(pts)
            if all(v%2 == 0 for v in p)}
    return pts,add,scale,tors

def fibers(d, compressed):
    pts,add,scale,tors = tables(d)
    fam = {n:{} for n in (7,10,11)}
    U = {n:univ(n) for n in fam}
    for i,j in product(range(len(pts)),repeat=2):
        f = {(a,b):add[scale[a][i]][scale[b][j]] for a,b in product(range(q),repeat=2)}
        memo = {}
        for n in fam:
            for z,cap in U[n].items():
                masks = []
                for layer in z:
                    if layer not in memo:
                        im = {f[x] for x in layer}
                        if compressed:
                            im = {tors[x] for x in im if x in tors}
                        memo[layer] = sum(1<<x for x in im)
                    masks.append(memo[layer])
                fam[n].setdefault(tuple(masks),(cap,pts[i],pts[j]))
    return fam,add

def engine(add):
    @lru_cache(maxsize=160000)
    def plus(a,b):
        ans = 0
        for i in bits(a):
            for j in bits(b):
                ans |= 1 << add[i][j]
        return ans
    def step(state, layer, D):
        w = [0]*(D+1)
        for i,a in enumerate(state):
            for j,b in enumerate(layer[:D+1-i]):
                if a and b:
                    w[i+j] |= plus(a,b)
        return tuple(w)
    return step

# Full R_i(j), including non-involutions, for every ordered cap and map into C4^2.
fam, add = fibers(2, False)
F = {n:minimal(z[:2] for z in fam[n]) for n in fam}
step = engine(add)
states = [(1,0)]
print("rank 5: exact local antichain sizes", {n:len(v) for n,v in F.items()})
for n in (7,7,10,11):
    states = minimal(step(s,f,1) for s in states for f in F[n])
    print("added",n,"minimal states",len(states),flush=True)
bad = [s for s in states if not s[1]&1]
print("rank 5 exact: misses",len(bad),"minimum deficit-1 support size",
      min(s[1].bit_count() for s in states),flush=True)
if bad:
    def reconstruct(i, s, path):
        if i == 4:
            if not s[1]&1:
                print("RANK 5 COUNTEREXAMPLE",path,s,flush=True)
                return True
            return False
        n = (7,7,10,11)[i]
        for f in F[n]:
            ns = step(s,f,1)
            rep = next(rep for z,rep in fam[n].items() if z[:2]==f)
            if reconstruct(i+1,ns,path+[rep]):
                return True
        return False
    reconstruct(0,(1,0),[])

# In C4^3 take the actual two-torsion INTERSECTION AFTER pushing each full R_i.
# Convolution here gives sufficient positive certificates; misses need full C4^3.
fam,_ = fibers(3, True)
F = {n:minimal(fam[n]) for n in fam}
step = engine([[i^j for j in range(8)] for i in range(8)])
print("kernel rank 3: local antichain sizes", {n:len(v) for n,v in F.items()})
# Quotient by simultaneous GL(3,2) action as well as coordinatewise dominance.
perms = []
for a,b,c in product(range(1,8),repeat=3):
    cols = [0,a,b,a^b,c,c^a,c^b,a^b^c]
    if len(set(cols)) == 8:
        perms.append(tuple(sum(1<<cols[i] for i in bits(m)) for m in range(256)))
@lru_cache(maxsize=200000)
def canon(s):
    a,b,c = s
    return min((p[a],p[b],p[c]) for p in perms)
def advance(states,n):
    return minimal(canon(step(s,f,2)) for s in states for f in F[n])
small = [(1,0,0)]
for h in range(1,12):
    small = advance(small,7)
    if h%2:
        states = small
        for n in (10,10,11,11):
            states = advance(states,n)
        bad = [s for s in states if not s[2]&1]
        print("t",h+4,"small states",len(small),"terminal states",len(states),
              "unresolved",len(bad),"unresolved examples",bad[:5],flush=True)
```
