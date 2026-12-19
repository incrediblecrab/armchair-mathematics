```python
from itertools import product, permutations, combinations
from functools import cache
from collections import Counter
import numpy as np

W = list(product(range(4), repeat=4))
D4 = [tuple((i+d*j) % 4 for j in range(4)) for i in range(4) for d in (1,-1)]
sat = np.array([15 if m.bit_count() >= 3 else m for m in range(16)], dtype=np.uint8)
pc = np.array([m.bit_count() for m in range(16)], dtype=np.uint8)

def canonical(w):
    used = list(dict.fromkeys(w))
    perm = tuple(used + sorted(set(range(4))-set(used)))
    return tuple(perm.index(c) for c in w), perm

CW = {w:canonical(w) for w in W}
reps = sorted({a for a,_ in CW.values()})

def path(t,w):
    i = t % 2
    a,x,b,y = w[i:]+w[:i]
    for mids in product(range(4),repeat=1+t//2):
        s = (x,)+mids+(y,)
        if all(c!=a and c!=b for c in s) and all(j!=k for j,k in zip(s,s[1:])):
            return True
    return False

accept = np.array([[path(t,w) for w in W] for t in range(4)])

def graph(faces):
    g = {}
    for h in faces:
        for i,j in zip(h,h[1:]+h[:1]):
            g.setdefault(i,set()).add(j)
            g.setdefault(j,set()).add(i)
    return g

@cache
def assignments(n):
    k = np.arange(4**n,dtype=np.uint32)
    return tuple(((k>>(2*i))&3).astype(np.uint8) for i in range(n))

@cache
def relabel(m,perm):
    return sum(1<<perm[j] for j in range(4) if m&(1<<j))

def cell(g,rim,fills=()):
    inner = sorted(set(g)-set(rim))
    covered = {v for h,t in fills for v in h}
    base = {}
    for w in reps:
        c = dict(zip(inner,assignments(len(inner))))
        c.update(zip(rim,(np.uint8(k) for k in w)))
        b = {v:np.left_shift(np.uint8(1),value) for v,value in c.items()}
        ok = np.ones(4**len(inner),dtype=bool)
        for h,t in fills:
            k = sum(c[v].astype(np.uint16)*(4**(3-i)) for i,v in enumerate(h))
            ok &= accept[t,k]
        masks = {}
        for v in g:
            if v in covered:
                masks[v] = np.uint8(15)
                continue
            m = np.uint8(0)
            for u in g[v]:
                m = m | b[u]
            masks[v] = sat[m]
            if v not in rim:
                ok &= pc[m] >= min(3,len(g[v]))
        packed = np.zeros(len(ok),dtype=np.uint32)
        for v in rim:
            packed = (packed<<4) | masks[v]
        S = np.unique(packed[ok]).tolist()
        keep = []
        for m in sorted(S,key=int.bit_count,reverse=True):
            if not any((m|u)==u for u in keep):
                keep.append(m)
        base[w] = tuple(tuple((m>>s)&15 for s in (12,8,4,0)) for m in keep)
    return {w:tuple(tuple(relabel(a,perm) for a in row) for row in base[key])
            for w,(key,perm) in CW.items()}

# The open F--I chain is (p,x,q,z), (p,z,q,y). Keep the possible
# individual masks at z, NOT their union. The omitted path, when
# compatible, satisfies p,q,x,y itself, so their masks may be projected out.
def project(tab,o,slot):
    out = [0]*32
    for w,rows in tab.items():
        p,l,q,r = (w[j] for j in o)
        if p==0 and q in (0,1):
            k = 16*q+4*l+r
            for row in rows:
                out[k] |= 1<<row[o[slot]]
    return tuple(out)

@cache
def compatible(a,b):
    return any((i|j).bit_count()>=3 for i in range(16) if a>>i&1
               for j in range(16) if b>>j&1)

@cache
def joint(f,h):
    return tuple(sum(1<<(4*x+y) for x,y in product(range(4),repeat=2)
                     if any(compatible(f[16*q+4*x+z],h[16*q+4*z+y])
                            for z in range(4))) for q in (0,1))

R = (0,2,8,3)
H = ((0,1,7,3),(1,4,8,7))
F = graph((R,*H,(0,1,6),(0,2,4),(0,4,6),(1,4,6),(2,4,8),
           (3,5,7),(3,5,8),(5,7,8)))
fs = Counter()
for t,u in product(range(4),repeat=2):
    tab = cell(F,R,((H[0],t),(H[1],u)))
    for o in D4:
        fs[project(tab,o,3)] += 1
assert sum(fs.values())==128

# Icosahedron: top 0, upper ring U, lower ring L, bottom 11.
# Delete 0--U0 for the seam. For completeness distinguish a vertex
# puncture (pentagon) from a second edge deletion (quadrilateral).
U = lambda i:1+i%5
L = lambda i:6+i%5
faces = [h for i in range(5) for h in
         ((0,U(i),U(i+1)),(U(i),U(i+1),L(i)),
          (U(i),L(i-1),L(i)),(11,L(i),L(i+1)))]
I = graph(faces)
seam = (0,U(1),U(0),U(4))
I[0].remove(U(0))
I[U(0)].remove(0)
off = set(I)-set(seam)
vp = [v for v in sorted(off) if I[v]<=off]
ep = [(u,v) for u,v in combinations(sorted(off),2) if v in I[u]
      and len(I[u]&I[v])==2 and (I[u]&I[v])<=off]
print("seam:",seam,"vertex punctures:",vp,"edge punctures:",ep,flush=True)

filters = [tuple(sum(1<<(4*x+y) for x,y in product(range(4),repeat=2)
                     if path(t,(0,x,q,y))) for q in (0,1)) for t in range(4)]
# A,B belong to the equal branch, C,D to the unequal branch.
probes = ((0,1,1),(0,1,2),(1,2,2),(1,2,3))
for kind,punctures in (("vertex",vp),("edge",ep)):
    hs = Counter()
    for cut in punctures:
        g = {v:set(nei) for v,nei in I.items()}
        if kind=="vertex":
            for v in g.pop(cut):
                g[v].remove(cut)
        else:
            u,v = cut
            g[u].remove(v)
            g[v].remove(u)
        tab = cell(g,seam)
        for o in D4:
            hs[project(tab,o,1)] += 1
    raw,abcd,closed = Counter(),Counter(),Counter()
    for f,nf in fs.items():
        for h,nh in hs.items():
            J = joint(f,h)
            mult = nf*nh
            raw[tuple(k.bit_count() for k in J)] += mult
            abcd["".join(s for s,(q,x,y) in zip("ABCD",probes) if J[q]>>(4*x+y)&1)] += mult
            for t,fil in enumerate(filters):
                sizes = tuple((k&m).bit_count() for k,m in zip(J,fil))
                closed[(t,*sizes)] += mult
    assert sum(closed.values())==128*8*len(punctures)*4
    print(kind,"open relations (equal,unequal ordered tip-pair counts):",sorted(raw.items()))
    print("adjacent-distinct joint types before filling:",sorted(abcd.items()))
    print("closed (t,equal tip-pairs,unequal tip-pairs) -> specs:",sorted(closed.items()))
    print("both branches empty:",sum(n for (t,a,b),n in closed.items() if not(a or b)),flush=True)
```
