```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
import numpy as np

# Boundary cyclically H,L,X,R = 0,1,2,3. Successive sectors share HR=HL.
# Enumerate the same diamond family, plus both orientations of an octahedron
# minus one edge, with independent face guards on any subset of its six faces.
H,L,X,R = range(4)
pop = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
perms = [(0,)+p for p in permutations((1,2,3))]
ren = [[sum(1<<p[i] for i in range(4) if m>>i&1)
        for m in range(16)] for p in perms]

@lru_cache(None)
def representatives(n):
    return [c for tail in product(range(4),repeat=n-1)
            for c in [(0,)+tail]
            if list(dict.fromkeys(i for i in c if i)) ==
               list(range(1,1+len(set(c)-{0})))]

@lru_cache(None)
def guardbits(g):
    return np.array([[1<<i for i in a] for a in product(range(4),repeat=g)],
                    dtype=np.uint8).reshape(4**g,g)

def signatures(tri,guards):
    n = 1+max(max(f) for f in tri)
    adj = [set() for _ in range(n)]
    for f in tri:
        for i in f:
            adj[i].update(set(f)-{i})
    gs = guardbits(len(guards))
    add = np.zeros((4**len(guards),n),dtype=np.uint8)
    for j,f in enumerate(guards):
        for i in f:
            add[:,i] |= gs[:,j]
    deg = [len(adj[i])+sum(i in f for f in guards) for i in range(n)]
    inside = [i for i in range(n) if i not in (H,L,R)]
    partial = set()
    for c in representatives(n):
        if any(len({c[i] for i in f})<3 for f in guards):
            continue
        base = np.array([sum(1<<x for x in {c[j] for j in a}) for a in adj],
                        dtype=np.uint8)
        m = add|base
        good = np.ones(len(m),dtype=bool)
        for i in inside:
            good &= pop[m[:,i]]>=min(3,deg[i])
        if good.any():
            mask = m[good].astype(np.int32)
            for v in np.unique(mask[:,H]*256 + mask[:,L]*16 + mask[:,R]):
                v = int(v)
                partial.add((c[L],v//16%16,c[R],v%16,v//256))
    return frozenset((p[l],d[a],p[r],d[b],d[h])
                     for l,a,r,b,h in partial for p,d in zip(perms,ren))

def diamond(f,g,t,u):
    n=4
    tri,guards=[],[]
    for F,q in ((f,t),(g,u)):
        if q<0:
            tri.append(F)
        else:
            for i in range(3):
                child=(F[i],F[(i+1)%3],n)
                tri.append(child)
                if q>>i&1:
                    guards.append(child)
            n+=1
    return signatures(tri,guards)

families = {"D":{}, "O":{}}
for d,(f,g) in enumerate((((H,L,X),(H,X,R)),((H,L,R),(L,X,R)))):
    for t,u in product(range(-1,8),repeat=2):
        families["D"][d,t,u]=diamond(f,g,t,u)
# O0: deleted HX, center 4 opposite X, center 5 opposite H.
# O1: rotate that marked disk one boundary step.
for o in (0,1):
    tri0=[(H,L,4),(H,4,R),(X,L,5),(X,5,R),(4,L,5),(4,5,R)]
    tri=[tuple((v+o)%4 if v<4 else v for v in f) for f in tri0]
    for g in range(64):
        families["O"][o,g]=signatures(tri,[f for i,f in enumerate(tri) if g>>i&1])

for k,D in families.items():
    print(k,"patches, distinct, signature range, pair profile:",
          len(D),len(set(D.values())),(min(map(len,D.values())),max(map(len,D.values()))),
          sorted(Counter(len({(l,r) for l,a,r,b,h in S}) for S in D.values()).items()),
          flush=True)
assert len(set(families["D"].values()))==129

# Stronger test than powers of two fixed patches: arbitrary ordered sectors.
# Open a word at a port of color 1. Assume its incoming mask contains
# {0,2}. If the last sector returns color 1 with a mask containing {0,2},
# the word can be closed or concatenated with any other such word.
# Keep the hub mask EXACT. Port masks may be weakened after exporting an
# exact signature: this makes subsetting of reachable states more effective.
subs=[[1|(j<<1) for j in range(8) if (1|(j<<1)) & ~b == 0] for b in range(16)]

def table(S):
    raw=[set() for _ in range(32)]
    for l,a,r,b,h in S:
        assert a&1 and b&1
        for j in range(8):
            if (a|1|(j<<1)).bit_count()>=3:
                raw[8*l+j].update((8*r+(v>>1),h) for v in subs[b])
    return tuple(sum(1<<i for i in {32*(old|h)+s for s,h in raw[j]})
                 for old in range(16) for j in range(32))

def minimal(seq):
    out=[]
    for a in sorted(set(seq),key=int.bit_count):
        if not any((a&b)==b for b in out):
            out.append(a)
    return out

@lru_cache(maxsize=16384)
def onbits(z):
    ans=[]
    while z:
        a=z&-z
        ans.append(a.bit_length()-1)
        z-=a
    return ans

def advance(z,T):
    out=0
    for i in onbits(z):
        out |= T[i]
    return out

keys={}
for k,D in families.items():
    for idx,S in D.items():
        keys.setdefault(S,k+str(idx))
Tmap={S:table(S) for S in keys}
seed=1<<(8*1+(5>>1))
goal=sum(1<<(32*h+8*1+(5>>1)) for h in range(16) if h.bit_count()>=3)
for name,alphabet in [("D",families["D"].values()),("O",families["O"].values()),
                      ("D+O",keys.keys())]:
    ts=list({Tmap[s] for s in alphabet})
    layer=[seed]
    print(name,"distinct transfers",len(ts),flush=True)
    for n in range(1,6):
        candidates={advance(z,T) for z in layer for T in ts}
        layer=minimal(candidates)
        bad=[s for s in layer if not (s&goal)]
        print(name,"length",n,"candidate/minimal/failed anchored",
              (len(candidates),len(layer),len(bad)),flush=True)
        if len(layer)>1500:
            print("frontier cap; no inference for untested lengths",flush=True)
            break
```
