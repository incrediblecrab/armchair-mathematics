```python
import tempfile, pathlib, sys, itertools, pickle, time, shutil, importlib.util
from ctypes.util import find_library

work = pathlib.Path(tempfile.mkdtemp(prefix="ktt8_"))
src = r'''
import itertools, math
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

n = 8
V = [(i,j) for j in range(n+1) for i in range(j+1)]
vi = {v:k for k,v in enumerate(V)}
I = [k for k,(i,j) in enumerate(V) if 0<i<j<n]
rows = []
for (a,b),(c,d) in [((0,1),(1,1)), ((1,1),(1,0)), ((1,0),(0,-1))]:
    for i,j in V:
        pts = [(i,j),(i+a,j+b),(i+c,j+d),(i+a+c,j+b+d)]
        if all(p in vi for p in pts):
            r = np.zeros(len(V),dtype=np.int64)
            for p,k in zip(pts,[-1,1,1,-1]):
                r[vi[p]] += k
            rows.append(r)
R = np.array(rows)
D = R[:,I]
assert D.shape == (84,21)
lookup = {tuple(r):k for k,r in enumerate(R)}
perms = []
for perm in itertools.permutations(range(3)):
    def vertex(p):
        i,j = p
        w = (i,j-i,n-j)
        return w[perm[0]], n-w[perm[2]]
    vp = [vi[vertex(p)] for p in V]
    perms.append([lookup[tuple(r[vp])] for r in R])
perms = np.array(perms)

def canonical(s):
    return min(r.tobytes() for r in np.asarray(s,dtype=np.uint8)[perms])

def rank(A):
    if not len(A): return 0
    return DomainMatrix.from_list(A.tolist(),ZZ).rank()

def intvec(v):
    f = [Fraction(float(x)).limit_denominator(10**6) for x in v]
    t = math.lcm(*(x.denominator for x in f))
    z = [x.numerator*(t//x.denominator) for x in f]
    g = math.gcd(*z) or 1
    return np.array([x//g for x in z],dtype=object)

def cone(s):
    # The LP only proposes witnesses. Both sides of the claimed face are
    # verified with integer arithmetic; no tolerance decides either dimension.
    idx = np.flatnonzero(s==0)
    A = D[idx]
    m = len(A)
    if not m: return 21,21,(),(),()
    sol = linprog(np.r_[np.zeros(21),-np.ones(m)],
                  A_ub=np.c_[-A,np.eye(m)], b_ub=np.zeros(m),
                  bounds=[(None,None)]*21+[(0,1)]*m, method="highs")
    assert sol.success, sol.message
    y = intvec(sol.x[:21])
    q = intvec(-sol.ineqlin.marginals)
    ay = A.astype(object) @ y
    assert min(ay)>=0 and min(q)>=0 and not np.any(A.T.astype(object) @ q)
    assert np.all((ay>0) == (q==0))
    forced = q>0
    dim = 21-rank(A[forced])
    lin = 21-rank(A)
    # Zero rows in 'cut' alone suffice for the nontrigger:
    # the positive dependence forces equality, and in dimension two
    # a remaining nonzero inequality prevents a plane.
    cut = list(idx[forced])
    if dim==2 and lin<2:
        cut.append(int(idx[np.flatnonzero(~forced)[0]]))
    return dim,lin,tuple(map(int,cut)),tuple(y),tuple(q)

def pieri(p,q,k):
    lam = tuple(int(r<=p) for r in range(1,n+1))
    mu = tuple(int(r<=q) for r in range(1,n+1))
    nu = tuple(int(r<=k)+int(r<=p+q-k) for r in range(1,n+1))
    h = np.array([min(p,j)+min(i,min(k,j)+max(0,min(j-p,q-k)))
                  for i,j in V],dtype=np.int64)
    s = R@h
    assert min(s)>=0
    return lam,mu,nu,h,s

def tableaux(lam,mu,nu):
    # Enumerate exactly by LR reading word; output the corresponding hive.
    cells = [(r,c) for r in range(n) for c in range(nu[r],lam[r],-1)]
    pos = {p:k for k,p in enumerate(cells)}
    nb = [(pos.get((r-1,c),-1),pos.get((r,c+1),-1)) for r,c in cells]
    a = [0]*len(cells)
    used = [0]*n
    L = [sum(lam[:j]) for j in range(n+1)]
    def walk(k):
        if k==len(cells):
            assert tuple(used)==tuple(mu)
            yield np.array([L[j]+sum(r<j and v<=i for (r,c),v in zip(cells,a))
                            for i,j in V],dtype=np.int64)
            return
        r,c = cells[k]
        above,right = nb[k]
        lo = 1 if above<0 else a[above]+1
        hi = r+1 if right<0 else min(r+1,a[right])
        for v in range(lo,hi+1):
            t = v-1
            if used[t]>=mu[t] or (t and used[t]>=used[t-1]): continue
            used[t]+=1
            a[k]=v
            yield from walk(k+1)
            used[t]-=1
    yield from walk(0)

def addpart(a,b):
    return tuple(x+y for x,y in zip(a,b))
'''
(work/"h8.py").write_text(src)
sys.path.insert(0,str(work))
import h8
import numpy as np
from collections import Counter

print("workspace",work,"z3-python",bool(importlib.util.find_spec("z3")),
      "z3-cli",shutil.which("z3"),"libz3",find_library("z3"),flush=True)

# Seed the unrestricted cuts with all unordered pairs of column-Pieri anchors.
# For each pair this tests ALL positive multiplicities, not just (1,1):
# the support stays fixed and the slack increases componentwise.
gens = {}
for p,q in itertools.product(range(9),repeat=2):
    for k in range(max(0,p+q-8),min(p,q)+1):
        g = h8.pieri(p,q,k)
        gens.setdefault(g[-1].tobytes(),((p,q,k),g))
G = list(gens.values())
pairs = list(itertools.combinations_with_replacement(range(len(G)),2))
supports, offsets, outcomes = {}, {}, Counter()
seen_candidates = set()
start = time.monotonic()
for shard in range(48):
    for i,j in pairs[shard::48]:
        tag,g = G[i]
        tag2,f = G[j]
        s = g[-1]+f[-1]
        key = h8.canonical(s>0)
        if key not in supports:
            supports[key] = h8.cone(np.frombuffer(key,dtype=np.uint8))
        dim,lin,*_ = supports[key]
        if dim<3 and lin<2:
            outcomes[dim,lin,"support cut"]+=1
            continue
        sk = h8.canonical(s)
        if sk in offsets:
            outcomes[dim,lin,"offset cut"]+=1
            continue
        bd = tuple(h8.addpart(g[t],f[t]) for t in range(3))
        anchor = g[3]+f[3]
        us = []
        for h in h8.tableaux(*bd):
            u = h[h8.I]-anchor[h8.I]
            if not np.any(u): continue
            assert np.array_equal(h8.R@h,s+h8.D@u) and min(s+h8.D@u)>=0
            us.append(u)
            if len(us)==3: break
        if len(us)==3:
            need = np.maximum(0,np.max([-h8.D@u for u in us],axis=0))
            assert np.all(need<=s) and len({u.tobytes() for u in us})==3
            offsets[sk] = (tag,tag2,tuple(map(int,need)),[u.tolist() for u in us])
            outcomes[dim,lin,"offset cut"]+=1
        else:
            outcomes[dim,lin,"exhausted"]+=1
            if sk not in seen_candidates:
                seen_candidates.add(sk)
                print("EXHAUSTED",tag,tag2,"boundary",bd,"dim,lineality",dim,lin,
                      "base internal coordinates",[anchor[h8.I].tolist()]+
                      [(anchor[h8.I]+u).tolist() for u in us],flush=True)

with (work/"seed.pkl").open("wb") as out:
    pickle.dump((supports,offsets,outcomes),out)
print("distinct generator slacks",len(G),"pair families",len(pairs),
      "support orbits",len(supports),"triggered slack orbits with offset certificates",len(offsets))
print("exact family counts by (span dimension,lineality,outcome):",sorted(outcomes.items()))
print("candidate orbits",len(seen_candidates),"seconds",round(time.monotonic()-start,2))
```
