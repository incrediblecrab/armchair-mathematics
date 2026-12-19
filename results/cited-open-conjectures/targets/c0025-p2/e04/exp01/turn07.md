```python
from itertools import product, combinations
from math import comb
from collections import Counter
from fractions import Fraction
from random import Random
import numpy as np

# Construct the two parabolic actions of the Tits group without an Atlas
# file. Start with the adjoint Chevalley representation of F4 over F2.
def add(a,b,k=1):
    return tuple(x+k*y for x,y in zip(a,b))
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def neg(a):
    return tuple(-x for x in a)

roots = set(product((-1,1), repeat=4))
for k in (1,2):
    for js in combinations(range(4),k):
        for signs in product((-2,2),repeat=k):
            v = [0]*4
            for j,s in zip(js,signs):
                v[j] = s
            roots.add(tuple(v))
R = sorted(roots)
idx = {r:i for i,r in enumerate(R)}
simple = [(0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1)]
assert len(R)==48
def coords(r):
    d = r[0]
    a = (r[1]+d)//2
    b = (r[2]+2*a+d)//2
    c = (r[3]+2*b+d)//2
    return (a,b,c,d)
def coroot(r):
    return tuple(c*dot(s,s)//dot(r,r) for c,s in zip(coords(r),simple))
def sigma(r):
    return tuple(sum(c*s[j] for c,s in zip(coroot(r)[::-1],simple)) for j in range(4))
assert all(sigma(sigma(r))==r for r in R)

dim = 52
one = tuple(1<<j for j in range(dim))
def lin(a,v):
    ans = 0
    while v:
        t = v & -v
        ans ^= a[t.bit_length()-1]
        v ^= t
    return ans
def times(a,b):
    return tuple(lin(a,v) for v in b)
def xroot(r):
    col = list(one)
    for i,s in enumerate(R):
        if s==neg(r):
            col[i] ^= 1<<idx[r]
            for j,v in enumerate(coroot(r)):
                if v%2:
                    col[i] ^= 1<<(48+j)
        elif s!=r:
            p = 0
            while add(s,r,-p-1) in roots:
                p += 1
            j = 1
            while (v:=add(s,r,j)) in roots:
                if comb(p+j,j)%2:
                    col[i] ^= 1<<idx[v]
                j += 1
    for j,s in enumerate(simple):
        if (2*dot(r,s)//dot(s,s))%2:
            col[48+j] ^= 1<<idx[r]
    return tuple(col)

X = {r:xroot(r) for r in R}
assert all(times(a,a)==one for a in X.values())
def weyl(r):
    return times(X[r],times(X[neg(r)],X[r]))
def subgroup(seed, gens, act):
    objects, ids = [seed], {seed:0}
    for v in objects:
        for s in gens:
            w = act(s,v)
            if w not in ids:
                ids[w] = len(objects)
                objects.append(w)
    return objects,ids

a,b,c,d = simple
U14 = times(X[a],X[d])
W14 = times(weyl(a),weyl(d))
bc = times(weyl(b),weyl(c))
W23 = times(bc,bc)
b2roots = [b,c,add(b,c),add(b,c,2)]
def pairmul(s,v):
    return (times(s[0],v[0]),times(s[1],v[1]))
pairs,_ = subgroup((one,one),[(X[r],X[sigma(r)]) for r in b2roots],pairmul)
fixed = [s for s,t in pairs if s==t]
assert len(pairs)==16 and len(fixed)==4
U23 = next(s for s in fixed if times(s,s)!=one)
gens = [U14,U23,W14,W23]
theta = max(R,key=lambda r:sum(coords(r)))
pts, pos = subgroup(1<<idx[theta],gens,lin)
assert len(pts) in (1755,2925)
P = [np.array([pos[lin(s,v)] for v in pts],dtype=np.uint16) for s in gens]
move, = (i for i in [2,3] if P[i][0]!=0)
panel,_ = subgroup(0,[P[0],P[1],P[move]],lambda s,v:int(s[v]))
assert len(panel) in (3,5)
blocks, bpos = subgroup(tuple(sorted(panel)),P,lambda s,v:tuple(sorted(int(s[j]) for j in v)))
Q = [np.array([bpos[tuple(sorted(int(s[j]) for j in b))] for b in blocks],dtype=np.uint16)
     for s in P]
assert {len(pts),len(blocks)}=={1755,2925}
print("Folded F4 actions:",len(pts),len(blocks),"panel size",len(panel),flush=True)

def count(G):
    n = len(G[0])
    N = 17971200
    Horder = N//n
    ident = np.arange(n,dtype=np.uint16)
    def inverse(g):
        v = np.empty_like(g)
        v[g] = ident
        return v

    # These generators lie in the derived group by construction.
    # Prove they generate it by certifying orbit size times stabilizer size.
    random = Random(2925)
    alphabet = G+[inverse(g) for g in G]
    def word():
        v = ident
        for _ in range(24):
            v = random.choice(alphabet)[v]
        return v
    S = []
    for _ in range(6):
        u,v = word(),word()
        S.append(inverse(u)[inverse(v)[u[v]]])

    trans = np.empty((n,n),dtype=np.uint16)
    trans[0] = ident
    seen = {0}
    todo = [0]
    for i in todo:
        for s in S:
            j = int(s[i])
            if j not in seen:
                seen.add(j)
                todo.append(j)
                trans[j] = s[trans[i]]
    assert len(todo)==n
    back = np.empty_like(trans)
    back[np.arange(n)[:,None],trans] = ident
    HH = [ident.tobytes()]
    known = set(HH)
    hgens = []
    for i in todo:
        for s in S:
            h = back[s[i]][s[trans[i]]]
            assert h[0]==0
            if h.tobytes() in known:
                continue
            hgens.append(h)
            for raw in HH:
                old = np.frombuffer(raw,dtype=np.uint16)
                for z in hgens:
                    value = z[old].tobytes()
                    if value not in known:
                        HH.append(value)
                        known.add(value)
            assert Horder%len(HH)==0
            if len(HH)==Horder:
                break
        if len(HH)==Horder:
            break
    assert n*len(HH)==N
    del trans,back
    hist = Counter(int(np.count_nonzero(np.frombuffer(raw,dtype=np.uint16)==ident)) for raw in HH)
    # A mark k>0 is the fixed count of <h>. Double-count incident
    # (point, element) pairs with that mark to get the full element weight.
    assert 0 not in hist
    mass = {}
    for k,v in sorted(hist.items()):
        mass[k],r = divmod(n*v,k)
        assert not r
    D = N-sum(mass.values())
    assert sum(k*w for k,w in mass.items())==N
    print("Tits: index",n,"|H|",len(HH),"H histogram (positive mark,frequency)",sorted(hist.items()),
          "D",D,"delta",Fraction(D,N),"89|G|-325D",89*N-325*D,flush=True)
    if n==2925:
        assert D*325==89*N
count(P)
count(Q)
```
