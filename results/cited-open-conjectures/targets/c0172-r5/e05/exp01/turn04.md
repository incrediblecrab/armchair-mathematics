```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

# Self-contained: no files persist between runs. Boundary order is P,L,Q,R;
# the vertex indices are P=0,Q=1,L=2,R=3.
def tile(a):
    N = [set() for _ in range(4)]
    def edge(x,y):
        N[x].add(y); N[y].add(x)
    for x,y in product((0,1),(2,3)):
        edge(x,y)
    marks = []
    if a != "_":
        i,j,s,t = (2,3,0,1) if a[0]=="V" else (0,1,2,3)
        ds = tuple(map(int,a[1:]))
        path = [i]+list(range(4,3+len(ds)))+[j]
        N.extend(set() for _ in ds[1:])
        for x,y,d in zip(path,path[1:],ds):
            edge(x,y)
            for k,z in enumerate((s,t)):
                edge(x,z); edge(y,z)
                if d & (1<<k):
                    marks.append((x,y,z))
    for tri in marks:
        m = len(N); N.append(set())
        for x in tri:
            edge(m,x)
    return N,marks

C = range(4)
sat = [15 if i.bit_count()>=3 else i for i in range(16)]
def prune(rows):
    by = {}
    for l,r,x,y,p,q in rows:
        m = sat[x] | (sat[y]<<4) | (sat[p]<<8) | (sat[q]<<12)
        by.setdefault((l,r),set()).add(m)
    out = []
    for (l,r),ms in sorted(by.items()):
        best = []
        for m in sorted(ms,key=lambda m:(-m.bit_count(),m)):
            if not any((m&b)==m for b in best):
                best.append(m)
        out.extend((l,r,m&15,(m>>4)&15,(m>>8)&15,m>>12) for m in sorted(best))
    return tuple(out)

@lru_cache(None)
def local(a,q,canonical=True):
    N,marks = tile(a)
    out = set()
    for free in product(C,repeat=len(N)-2-(len(marks) if canonical else 0)):
        c = [0,q,*free]
        if canonical:
            for tri in marks:
                cs = {c[v] for v in tri}
                if len(cs)<3:
                    break
                c.append(6-sum(cs))
            if len(c)!=len(N):
                continue
        masks = [sum(1<<j for j in {c[v] for v in nn}) for nn in N]
        if all(masks[v].bit_count()>=min(3,len(N[v])) for v in range(4,len(N))):
            out.add((c[2],c[3],masks[2],masks[3],masks[0],masks[1]))
    return prune(out)

@lru_cache(None)
def bare(a):
    N,_ = tile(a)
    return tuple(len(N[v])==2 for v in (2,3))

@lru_cache(maxsize=6000)
def append(A,B,t):
    by = [[] for _ in C]
    for s,r,z,w,u,v in B:
        by[s].append((r,z,w,u,v))
    return prune((l,r,x,w,p|u,q|v)
                 for l,s,x,y,p,q in A for r,z,w,u,v in by[s]
                 if (y|z).bit_count()>=t)

def answer(word,q):
    A = local(word[0],q)
    for a,b in zip(word,word[1:]):
        A = append(A,local(b,q),2 if bare(a)[1] and bare(b)[0] else 3)
    t = 2 if bare(word[-1])[1] and bare(word[0])[0] else 3
    return any(l==r and (x|y).bit_count()>=t and p==v==15
               for l,r,x,y,p,v in A)

def graph(word):
    n = len(word)
    assert n>=3
    N = [set() for _ in range(2+n)]
    for i,a in enumerate(word):
        T,_ = tile(a)
        ids = [0,1,2+i,2+(i+1)%n]+list(range(len(N),len(N)+len(T)-4))
        N.extend(set() for _ in T[4:])
        for j,nn in enumerate(T):
            N[ids[j]].update(ids[k] for k in nn)
    assert all(v not in nn and all(v in N[u] for u in nn) for v,nn in enumerate(N))
    return N

def solve(N,q):
    var = lambda v,c: 1+4*v+c
    with Solver(name="g3") as s:
        for v,nn in enumerate(N):
            s.add_clause([var(v,c) for c in C])
            for i,j in combinations(C,2):
                s.add_clause([-var(v,i),-var(v,j)])
            for F in combinations(C,min(3,len(nn))-1):
                s.add_clause([var(u,c) for u in nn for c in C if c not in F])
        if not s.solve(assumptions=[var(0,0),var(1,q)]):
            return False
        m = set(s.get_model())
        col = [next(c for c in C if var(v,c) in m) for v in range(len(N))]
        assert all(len({col[u] for u in nn})>=min(3,len(nn)) for nn in N)
        return True

alphabet = ["_"]+[a+"".join(map(str,d)) for a in "VH" for k in (1,2)
                  for d in product(C,repeat=k)]
for a,q in product(alphabet,(0,1)):
    # Verify the exact Pareto transfer agrees with unrestricted tip colors.
    assert local(a,q)==local(a,q,False), (a,q)
print("Joint generators (including two degree flags):",
      len({(bare(a),local(a,0),local(a,1)) for a in alphabet}))
print("Maximum reduced relation sizes by pole case:",
      [max(len(local(a,q)) for a in alphabet) for q in (0,1)])

counts = Counter()
for gs in product(("","V0","V1","V2","V3"),repeat=3):
    w = tuple(s for a,g in zip(("V33","H0","H0"),gs) for s in (a,g) if s)
    N = graph(w)
    assert sum(map(len,N)) == 2*(3*len(N)-7)
    G = nx.Graph({v:list(nn) for v,nn in enumerate(N)})
    planar,em = nx.check_planarity(G)
    assert planar
    seen = set()
    lens = [len(em.traverse_face(u,v,seen)) for u in em for v in em[u] if (u,v) not in seen]
    assert sorted(lens)==[3]*(len(lens)-1)+[4]
    T = tuple(answer(w,q) for q in (0,1))
    S = tuple(solve(N,q) for q in (0,1))
    assert T==S and any(S),(w,T,S)
    counts[T]+=1
print("125 controls under stated gap convention (equal, unequal):",dict(counts))
print("Composition cache:",append.cache_info())
```
