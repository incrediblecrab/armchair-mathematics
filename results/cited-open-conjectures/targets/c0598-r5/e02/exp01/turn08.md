```python
from itertools import combinations, permutations
from collections import defaultdict
from functools import lru_cache
from time import monotonic
import numpy as np
from pysat.solvers import Glucose4

# One clique A of size six; the other three have unrestricted size.
# Keep the entire A-neighborhood of each named outside vertex. A guard
# misses at least three vertices in A, as in the size-four calculation.
n = 6
m = np.array([s for s in range(1 << n) if s.bit_count() <= n-3])
K = len(m)
idof = {int(s): i for i,s in enumerate(m)}
bits = range(n)
edges3 = list(combinations(range(3),2))
P3 = list(permutations(range(3)))
start = monotonic()

def emask(E):
    return sum(1 << (j*(j-1)//2+i) for i,j in E)

bad = [defaultdict(set) for _ in range(3)]
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    E = {tuple(sorted(t)) for t in zip(p,p[1:])}
    for na in range(3):
        q = 6-na
        if na == 2 and (4,5) not in E:
            continue
        h = emask((i,j) for i,j in E if j<q)
        profiles = tuple(sorted(sum(1<<i for i in range(q) if (i,j) in E)
                                for j in range(q,6)))
        bad[na][h].add(profiles)

def induced(E,I):
    return emask((i,j) for i,j in combinations(range(len(I)),2)
                 if (I[i],I[j]) in E)

def sym(L):
    old = L.copy()
    for p in P3:
        for f in range(8):
            g = sum(((f>>edges3.index(tuple(sorted((p[i],p[j])))))&1)<<h
                    for h,(i,j) in enumerate(edges3))
            L[:,:,:,f] &= old[:,:,:,g].transpose(tuple(np.argsort(p)))

# Canonicalize the ordered first two masks by permuting A. Record the
# induced permutation of all possible third masks to undo this safely.
images = {}
reps = defaultdict(list)
for i,x in enumerate(m):
    for j,y in enumerate(m):
        order = tuple(sorted(bits,key=lambda a: (-int(x>>a&1),-int(y>>a&1),a)))
        if order not in images:
            images[order] = np.array([idof[sum(int(s>>a&1)<<h
                                               for h,a in enumerate(order))]
                                      for s in m])
        pm = images[order]
        reps[int(pm[i]),int(pm[j])].append((i,j,pm))

@lru_cache(None)
def four(i,j,e,r):
    # Outside vertices: x,y,z,u; z,u in D, u misses both guards.
    E = {(2,3)}
    if e: E.add((0,1))
    if r&1: E.add((0,2))
    if r&2: E.add((1,2))
    h = emask(E)
    tab = np.zeros((16,16),bool)
    for a,b in bad[2].get(h,()):
        tab[a,b] = tab[b,a] = True
    sig = [int(m[i]>>a&1) + 2*int(m[j]>>a&1) +
           4*((m[:,None]>>a)&1) + 8*((m[None,:]>>a)&1) for a in bits]
    ok = np.ones((K,K),bool)
    for a,b in combinations(bits,2):
        ok &= ~tab[sig[a],sig[b]]
    return ok

def guard_pair(L):
    out = L.copy()
    for (i,j),orbit in reps.items():
        avail = ((1<<n)-1) ^ int(m[i]|m[j])
        inc = (m[:,None] & ~m[None,:] & avail) != 0
        inc &= inc.T.copy()
        for e in range(2):
            at = L[i,j,:,e]
            W = inc & four(i,j,e,0) & at[:,None] & at[None,:]
            for r in range(4):
                R = four(i,j,e,r)
                ok = ((R @ W) & R).any(axis=1)
                for x,y,pm in orbit:
                    out[x,y,:,e+2*r] &= ok[pm]
    sym(out)
    return out

# SAT projection for guards a in A and x in B with a retained z in C.
# Outside vertices x,z,u,v,w,t have sides B,C,C,C,D,D. u,v,w,t are
# the required C4. Only z--w and z--t are unspecified. True-twin
# duplication permits z to be distinct even if it was a witness vertex.
@lru_cache(None)
def base(e,r):
    E = {(1,2),(1,3),(2,3),(4,5),(2,4),(3,5)}
    if e: E.add((0,1))
    if r&1: E.add((1,4))
    if r&2: E.add((1,5))
    cnf = []
    def ab(v,a): return 1+v*n+a
    def typ(v,i): return 1+6*n+v*K+i

    for v in range(6):
        cnf.append([typ(v,i) for i in range(K)])
        for i,s in enumerate(m):
            for a in bits:
                cnf.append([-typ(v,i),ab(v,a) if s>>a&1 else -ab(v,a)])
    # Forbid every induced P6 on zero, one or two A vertices. No other
    # induced P6 is possible because A is a clique.
    for na in range(3):
        for I in combinations(range(6),6-na):
            H = induced(E,I)
            for pr in bad[na].get(H,()):
                for aa in permutations(bits,na):
                    cnf.append([(-ab(v,a) if mask>>h&1 else ab(v,a))
                                for a,mask in zip(aa,pr) for h,v in enumerate(I)])
    flags = [(c,d,int((0,c) in E)+4*int((c,d) in E))
             for c in (1,2,3) for d in (4,5)]
    return cnf,flags

def anchor_guard(L):
    P = np.zeros((K,K,2),bool)
    for i in sorted({i for i,j in reps}):
        js = [j for ii,j in reps if ii==i]
        for e in range(2):
            # One representative a in each incidence cell of x,z suffices.
            need = {}
            for j in js:
                if L[i,j,:,e::2].any():
                    cells = {}
                    for a in bits:
                        cells[int(m[i]>>a&1),int(m[j]>>a&1)] = a
                    need[j] = set(cells.values())
            for r in (0,1,3):  # r=2 exchanges both sides of the matching
                if not any(need.values()):
                    break
                cnf,flags = base(e,r)
                with Glucose4(bootstrap_with=cnf) as sol:
                    sol.add_clause([1+6*n+i])
                    for c,d,f in flags:
                        for u,v in zip(*np.where(~L[i,:,:,f])):
                            sol.add_clause([-1-6*n-c*K-int(u),-1-6*n-d*K-int(v)])
                    for j,rem in need.items():
                        for a in sorted(rem):
                            ass = [1+6*n+K+j] + [-1-v*n-a for v in (2,3,4,5)]
                            if sol.solve(assumptions=ass):
                                rem.remove(a)
            for j,rem in need.items():
                if not rem:
                    for x,y,pm in reps[i,j]:
                        P[x,y,e] = True
    return P & P.transpose(1,0,2)

L = np.ones((K,K,K,8),bool)
print("size-six anchor; masks, ordered pair orbits:",K,len(reps),flush=True)
for step in range(1,16):
    old = L.copy()
    L = guard_pair(L)
    mid = int(L.sum())
    P = anchor_guard(L)
    for f in range(8):
        L[:,:,:,f] &= P[:,:,f&1][:,:,None]
    sym(L)
    print("round",step,"triples after outside guards",mid,
          "supported nonedge/edge pairs",P.sum(axis=(0,1)).tolist(),
          "remaining triples",int(L.sum()),"seconds",round(monotonic()-start,1),
          flush=True)
    if not L.any() or np.array_equal(old,L):
        break
print("surviving outside mask sizes:",
      sorted({int(m[i]).bit_count() for i in np.flatnonzero(L.any(axis=(1,2,3)))}))
```
