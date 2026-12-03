```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import lcm, prod
from pathlib import Path
import tempfile
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

def cycles(*cc):
    p = list(range(24))
    for c in cc:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i-1] = j-1
    return Permutation(p)

a = cycles(tuple(range(1,24)))
b = cycles((3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16))
c = cycles((1,24),(2,23),(3,12),(4,16),(5,18),(6,10),
           (7,20),(8,14),(9,21),(11,17),(13,22),(15,19))
def move(g,s):
    return sum(1<<int(g[i]) for i in range(len(g)) if s>>i&1)
M24 = PermutationGroup([a,b,c])
for exps in [(0,1,5,6,7,9,11),(0,2,4,5,6,10,11)]:
    poly = sum(1<<i for i in exps)
    code = [0]
    for i in range(12):
        code += [w^(poly<<i) for w in code]
    O = {w|((w.bit_count()%2)<<23) for w in code if w.bit_count() in (7,8)}
    if len(O)==759 and all(move(g.array_form,w) in O for g in (a,b,c) for w in O):
        break
else:
    raise ArithmeticError("Golay coordinate labelling")

# W_23 heptads come from octads through coordinate 23. Distinguish
# coordinate 22, obtaining the 77 hexads and 176 heptads on 22 letters.
low = (1<<22)-1
blocks = sorted(w&low for w in O if w>>22==3)+sorted(w&low for w in O if w>>22==2)
ix = {w:22+i for i,w in enumerate(blocks)}
adj = np.zeros((275,275),dtype=np.uint8)
for i,w in enumerate(blocks):
    assert w.bit_count()==(6 if i<77 else 7)
    for j in range(22):
        adj[j,i+22] = ((w>>j)&1)^(i<77)
    for j,v in enumerate(blocks[:i]):
        adj[j+22,i+22] = (v&w).bit_count()==(
            0 if i<77 else 3 if j<77 else 1)
adj |= adj.T.copy()
assert np.all(adj.sum(axis=1)==112)
assert np.all(adj@adj==np.where(np.eye(275,dtype=bool),112,np.where(adj,30,56)))
near = np.nonzero(adj)[1].reshape(275,112)
rng = np.random.default_rng(20261212)

def extend(u,v):
    while True:
        au = np.column_stack((u,np.sort(u[near],axis=1)))
        av = np.column_stack((v,np.sort(v[near],axis=1)))
        _,both = np.unique(np.vstack((au,av)),axis=0,return_inverse=True)
        nu,nv = both[:275],both[275:]
        cu,cv = np.bincount(nu,minlength=550),np.bincount(nv,minlength=550)
        if not np.array_equal(cu,cv):
            return None
        stable = len(np.unique(u))==np.count_nonzero(cu)
        u,v = nu,nv
        if stable:
            break
    if max(cu)==1:
        g = np.argsort(v)[u].astype(np.uint16)
        assert np.array_equal(adj,adj[np.ix_(g,g)])
        return g
    col = min((int(cu[i]),i) for i in np.flatnonzero(cu>1))[1]
    x = int(np.flatnonzero(u==col)[0])
    new = int(max(u))+1
    uu = u.copy()
    uu[x] = new
    for y in rng.permutation(np.flatnonzero(v==col)):
        vv = v.copy()
        vv[y] = new
        g = extend(uu,vv)
        if g is not None:
            return g
    return None

u,v = np.zeros(275,dtype=int),np.zeros(275,dtype=int)
u[0],v[22] = 1,1
switch = extend(u,v)
assert switch is not None
_,sgs = M24.schreier_sims_incremental(base=[23,22])
m = [g.array_form for g in sgs if g(23)==23 and g(22)==22]
m = [np.array(g[:22]+[ix[move(g,w)] for w in blocks],dtype=np.uint16) for g in m]
assert all(np.array_equal(adj,adj[np.ix_(g,g)]) for g in m)
gens = m+[switch[g[np.argsort(switch)]] for g in m]
G = PermutationGroup([Permutation(g.tolist()) for g in gens])
N = int(G.order())
assert N==898128000 and G.is_transitive()
# Both generating copies of perfect M22 lie in Aut(graph)'=McL.
print("McL generated, exact order",N,flush=True)
outer = switch
for _ in range(25):
    if not G.contains(Permutation(outer.tolist())):
        break
    outer = extend(u,v)
else:
    raise ArithmeticError("no outer automorphism found")

def setorbit(seed):
    a = [tuple(sorted(map(int,seed)))]
    seen = {a[0]}
    for x in a:
        for g in gens:
            y = tuple(sorted(map(int,g[list(x)])))
            if y not in seen:
                seen.add(y)
                a.append(y)
                assert len(a)<=2025
    return np.array(a,dtype=np.uint16),seen
sets,keys = setorbit(range(22))
sets2,keys2 = setorbit(outer[:22])
print("22-coclique orbits:",len(keys),len(keys2),"intersection",len(keys&keys2),flush=True)
assert len(keys)==len(keys2)==2025

ident = np.arange(275,dtype=np.uint16)
trans = G.basic_transversals
k = min(range(len(trans)+1),key=lambda j:max(prod(map(len,trans[:j])),prod(map(len,trans[j:]))))
def expand(factors):
    cur = ident[None,:]
    for s in factors:
        ps = np.array([p.array_form for p in s.values()],dtype=np.uint16)
        cur = cur[:,ps].reshape(-1,275)
    return cur
T,H = expand(trans[:k]),expand(trans[k:])
assert len(T)*len(H)==N
def inverse(A):
    ai = np.empty_like(A)
    ai[np.arange(len(A))[:,None],A] = ident
    return ai
TI,HI = inverse(T),inverse(H)
B = np.asarray(G.base)
ih,it = np.arange(len(H))[:,None],np.arange(len(T))[:,None]
def pack(y):
    return np.ascontiguousarray(y).view(np.dtype("V"+str(2*len(B)))).ravel()
def matches(s,x):
    j = np.minimum(np.searchsorted(s,x),len(s)-1)
    return int(np.count_nonzero(s[j]==x))
def signature(g):
    g = g.tolist()
    used = bytearray(len(g))
    cc = Counter()
    for i in range(len(g)):
        j,k = i,0
        while not used[j]:
            used[j]=1
            j=g[j]
            k+=1
        if k:
            cc[k]+=1
    return tuple(sorted(cc.items()))
by_sig, rows = {},[]
covered = 0
def add(g):
    global covered
    st = signature(g)
    ts = pack(TI[it,g[T[:,B]]])
    if any(matches(orb,ts) for orb in by_sig.get(st,())):
        return False
    orb = np.unique(pack(H[ih,g[HI[:,B]]]))
    assert len(H)%len(orb)==0
    cen = (len(H)//len(orb))*matches(orb,ts)
    assert cen and N%cen==0
    size = N//cen
    by_sig.setdefault(st,[]).append(orb)
    rows.append((g.copy(),lcm(*(k for k,m in st)),size))
    covered += size
    assert covered<=N
    return True
add(ident)
for i in range(6000):
    if covered==N:
        break
    g = gens[i] if i<len(gens) else T[rng.integers(len(T)),H[rng.integers(len(H))]]
    if add(g):
        h = g
        for j in range(2,rows[-1][1]):
            h = g[h]
            add(h)
assert covered==N
print("McL ambient classes:",len(rows),"class sum:",covered,flush=True)
for label,A in [("vertices",ident[:,None]),("22-cocliques I",sets),("22-cocliques II",sets2)]:
    f = [int(np.count_nonzero(np.all(np.sort(g[A],axis=1)==A,axis=1))) for g,o,s in rows]
    assert sum(k*s for k,(_,_,s) in zip(f,rows))==N
    missing = [(o,s) for k,(_,o,s) in zip(f,rows) if k==0]
    D = sum(s for _,s in missing)
    print(label,len(A),"D",D,"delta",Fraction(D,N),"margin",325*D-89*N,
          "missed",sorted(Counter(missing).items()),flush=True)
work = Path(tempfile.mkdtemp(prefix="mcl-",dir="."))
np.savez_compressed(work/"graph.npz",adj=adj,gens=gens,outer=outer,
                    reps=[g for g,o,s in rows],sizes=[s for g,o,s in rows])
print("McL graph artifact:",work.name)
```
