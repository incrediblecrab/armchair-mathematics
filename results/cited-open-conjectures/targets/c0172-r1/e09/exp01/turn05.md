```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from time import monotonic
from pysat.solvers import Minisat22

# Contract the connected untouched set U to a vertex. In a proper
# 4-coloring of the contraction, all external neighbors of U avoid
# the contraction's color. Can the cluster extend EVERY such exterior?
# For a disk core H=G[U], try using just one external neighbor per ear
# (degree two in H), and no external help at any other vertex.
@lru_cache(None)
def dissections(a,b,triangles):
    if b==a+1:
        return ((),)
    D = []
    for k in ([1] if triangles else range(1,b-a)):
        for t in combinations(range(a+1,b),k):
            cell = (a,*t,b)
            for sub in product(*(dissections(i,j,triangles) for i,j in zip(cell,cell[1:]))):
                D.append((cell,)+sum(sub,()))
    return tuple(D)

def oct_insert(f,z):
    return [t for t in product(*[(v,z+i) for i,v in enumerate(f)]) if t!=f]

def cores(m):
    for d in dissections(0,m-1,m>=9):
        n = m
        F = []
        for f in d:
            if len(f)==3:
                F.append(f)
            else:
                F.extend((f[i-1],v,n) for i,v in enumerate(f))
                n += 1
        for insert in [(),*((i,) for i in range(len(F))),tuple(range(len(F)))]:
            nn,G = n,[]
            for i,f in enumerate(F):
                if i in insert:
                    G.extend(oct_insert(f,nn))
                    nn += 3
                else:
                    G.append(f)
            yield nn,G

def adj(n,F):
    N = [set() for _ in range(n)]
    for f in F:
        for i,j in combinations(f,2):
            N[i].add(j)
            N[j].add(i)
    return N

def actual(m,n,F,E):
    # Two distinct exterior components, each with a wheel beyond a
    # triangulated strip. Ears get exactly one public neighbor on a
    # strip if they are not its endpoints. Only the two cut vertices
    # on the private polygon need lie on the final outer rim.
    bare,marked = F.copy(),[]
    col = [None]*n
    for t,P in enumerate((list(range(m//2+1)),list(range(m//2,m))+[0])):
        q = len(col)
        L = len(P)
        w = [i%2 for i in range(L)]
        if L%2:
            w[-1] = 2
        w = [(c+t)%3 for c in w]
        col.extend(w)
        for i,(a,b) in enumerate(zip(P,P[1:])):
            if a in E:
                bare += [(a,b,q+i),(b,q+i,q+i+1)]
            else:
                bare += [(a,b,q+i+1),(a,q+i,q+i+1)]
        z = len(col)
        col.append(3)
        ext = [(q+(i-1)%L,q+i,z) for i in range(L)]
        f = ext.pop()
        ext.extend(oct_insert(f,len(col)))
        col.extend(col[v] for v in f)
        marked.extend(ext)
    N = adj(len(col),bare+marked)
    assert all(any(v<n for v in f) for f in bare)
    assert {v for f in marked for v in f}==set(range(n,len(N)))
    labels = tuple(col[min(v for v in N[e] if v>=n)] for e in E)
    return bare,marked,N,col,labels

def hall(n,N):
    slots = []
    for ns in N[:n]:
        inside = [u for u in ns if u<n]
        slots.extend([inside]*max(0,min(3,len(ns))-(len(ns)-len(inside))))
    owner = {}
    def aug(i,seen):
        for v in slots[i]:
            if v not in seen:
                seen.add(v)
                if v not in owner or aug(owner[v],seen):
                    owner[v]=i
                    return True
        return False
    return sum(not aug(i,set()) for i in range(len(slots)))

def canon(w):
    names = {}
    return tuple(names.setdefault(c,len(names)) for c in w)

@lru_cache(None)
def profiles(k):
    return sorted({canon(w) for w in product(range(3),repeat=k)})

def x(v,c):
    return 1+4*v+c

def clauses(N,demands):
    C = []
    for v,ns in enumerate(N):
        C.append([x(v,c) for c in range(4)])
        C.extend([-x(v,a),-x(v,b)] for a,b in combinations(range(4),2))
        if v in demands:
            for S in combinations(range(4),min(3,len(ns))-1):
                C.append([x(u,c) for u in ns for c in range(4) if c not in S])
    return C

def colors(s,n):
    pos = set(s.get_model())
    return [next(c for c in range(4) if x(v,c) in pos) for v in range(n)]

def verify(N,col,marked):
    # Rebuild the centered graph and check its actual open neighborhoods.
    A = [list(ns) for ns in N]
    col = col.copy()
    for f in marked:
        C = {col[v] for v in f}
        assert len(C)==3
        z = len(col)
        col.append(6-sum(C))
        A.append(f)
        for v in f:
            A[v].append(z)
    assert all(len({col[w] for w in ns})>=min(3,len(ns)) for ns in A)
    return len(A)

def run(m):
    stats,hist = Counter(),Counter()
    first = None
    for n,F in cores(m):
        H = adj(n,F)
        E = tuple(v for v,ns in enumerate(H) if len(ns)==2)
        bare,marked,N,col,labels = actual(m,n,F,E)
        h = hall(n,N)
        stats["constructed"] += 1
        if not h:
            continue
        stats["deficient"] += 1
        hist[h] += 1
        observed = canon(labels)
        C = clauses(H,range(n))
        actual_ok,universal = False,True
        with Minisat22(bootstrap_with=C) as s:
            for w in profiles(len(E)):
                stats["profiles"] += 1
                assumptions = [-x(v,c) for e,c in zip(E,w) for v in H[e]]
                if not s.solve(assumptions=assumptions):
                    stats["profile_unsat"] += 1
                    universal = False
                    if first is None:
                        first = dict(m=m,n=n,F=F,ears=E,labels=w,h=h)
                    continue
                c = colors(s,n)
                assert all(len({c[u] for u in ns})>=min(3,len(ns)) for ns in H)
                assert all(t not in {c[u] for u in H[e]} for e,t in zip(E,w))
                if w==observed:
                    perm = dict(zip(w,labels))
                    perm.update(zip(sorted(set(range(4))-set(perm)),
                                    sorted(set(range(4))-set(perm.values()))))
                    col[:n] = [perm[t] for t in c]
                    actual_ok = True
        stats["universal"] += universal
        if not actual_ok:
            stats["fallback"] += 1
            C = clauses(N,range(n))
            for f in marked:
                C.extend([-x(a,c),-x(b,c)] for a,b in combinations(f,2) for c in range(4))
            with Minisat22(bootstrap_with=C) as s:
                if not s.solve():
                    print("CANDIDATE",dict(U=list(range(n)),bare=bare,marked=marked),flush=True)
                    raise SystemExit
                col = colors(s,len(N))
        full_n = verify(N,col,marked)
        stats["verified"] += 1
        stats["max_base_order"] = max(stats["max_base_order"],len(N))
        stats["max_full_order"] = max(stats["max_full_order"],full_n)
    return stats,hist,first

start = monotonic()
for m in range(4,11):
    s,h,f = run(m)
    print("RIM",m,"STATS",dict(s),"DEFICIT_RANGE",(min(h),max(h)) if h else None,
          "FIRST_NONUNIVERSAL",f,flush=True)
    if monotonic()-start>165:
        break
```
