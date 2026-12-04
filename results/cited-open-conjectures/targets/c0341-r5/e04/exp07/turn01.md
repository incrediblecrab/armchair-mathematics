```python
from itertools import combinations
from collections import Counter
from fractions import Fraction as Q
from math import lcm
import numpy as np
import networkx as nx
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

def subdivision(n, paths):
    G = nx.empty_graph(n)
    for u,v,d in paths:
        a = len(G)
        nx.add_path(G, [u, *range(a,a+d-1), v])
    return G

P = subdivision(6, [(0,1,3),(0,2,3),(0,3,3),(1,2,3),(1,4,2),
                     (2,5,2),(3,4,1),(3,5,1),(4,5,2)])
# The depth-one nested scaffold suppresses to K4 with opposite 7-edge paths.
N = subdivision(4, [(0,1,7),(2,3,7),(0,2,1),(0,3,1),(1,2,1),(1,3,1)])

def image(m, perm):
    return sum(1 << perm[i] for i in range(len(perm)) if m >> i & 1)

def trace(m, rim):
    return sum(((m >> v) & 1) << j for j,v in enumerate(rim))

D = [tuple((a+s*i)%9 for i in range(9)) for a in range(9) for s in (1,-1)]
traces = [m for m in range(512) if not (m & ((m<<1) | (m>>8)))]
cls = {m:min(image(m,d) for d in D) for m in traces}
classes = sorted(set(cls.values()))
triples = [t for t in classes if t.bit_count()==3]

def analyse(G):
    ok, emb = nx.check_planarity(G)
    assert ok
    seen = set()
    faces = [emb.traverse_face(u,v,seen) for u in emb for v in emb[u] if (u,v) not in seen]
    rims = sorted(tuple(f) for f in faces if len(f)==9)
    assert rims and all(len(set(f))==9 for f in rims)
    # Exact shortest odd closed walk, by parity-lift BFS.
    lift = nx.Graph()
    for u,v in G.edges:
        for i in (0,1):
            lift.add_edge((u,i),(v,1-i))
    assert min(nx.shortest_path_length(lift,(v,0),(v,1)) for v in G)==9
    aut = [tuple(h[i] for i in G) for h in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    # Only one rim per automorphism orbit is needed for an invariant distribution.
    representatives = []
    covered = set()
    for f in rims:
        if frozenset(f) not in covered:
            representatives.append(f)
            covered.update(frozenset(h[i] for i in f) for h in aut)
    adj = [sum(1<<j for j in G[i]) for i in G]
    def indep(avail, chosen):
        if not avail:
            yield chosen
            return
        b = avail & -avail
        yield from indep(avail^b, chosen)
        yield from indep(avail & ~b & ~adj[b.bit_length()-1], chosen|b)
    used = set()
    orbits = []
    for m in indep((1<<len(G))-1,0):
        if m not in used:
            orb = sorted({image(m,h) for h in aut})
            used.update(orb)
            vertices = Counter(i for x in orb for i in G if x>>i&1)
            proj = [Counter(trace(x,f) for x in orb) for f in representatives]
            orbits.append((orb,vertices,proj))
    print("piece:",len(G),"face lengths",sorted(map(len,faces)),"rim reps",representatives,
          "independent sets/orbits",len(used),len(orbits))
    return len(G), representatives, orbits

bank = [analyse(P),analyse(N)]

def solve(which, allowed, label):
    # q_j is mass PER MEMBER of an independent-set orbit. Shared h_c is
    # probability PER EXACT MASK, not just the total in a dihedral class.
    rr=[]; cc=[]; vv=[]; rhs=[]; tags=[]
    def rows(values):
        start=len(rhs); rhs.extend(values); return start
    def column(entries, tag):
        j=len(tags); tags.append(tag)
        for i,v in entries:
            if v: rr.append(i); cc.append(j); vv.append(v)
        return j
    laws={t:[] for t in allowed}; marginal=[]
    for p in which:
        n,fs,orbits=bank[p]
        norm=rows([1]); v0=rows([0]*n)
        marginal += [(v0+i,-1) for i in range(n)]
        pos={}
        for h,f in enumerate(fs):
            for m in traces:
                if cls[m] in allowed:
                    r=rows([0]); pos[h,m]=r; laws[cls[m]].append((r,-1))
        for orb,vc,proj in orbits:
            if any(cls[m] not in allowed for counts in proj for m in counts):
                continue
            e=[(norm,len(orb))]+[(v0+i,x) for i,x in vc.items()]
            e += [(pos[h,m],x) for h,counts in enumerate(proj) for m,x in counts.items()]
            column(e,(p,orb[0]))
    js={t:column(laws[t],("law",t)) for t in sorted(allowed)}
    jp=column(marginal,("p",))
    A=coo_matrix((vv,(rr,cc)),shape=(len(rhs),len(tags)),dtype=np.int64).tocsr()
    c=np.zeros(len(tags),dtype=int); c[jp]=-1
    z=linprog(c,A_eq=A,b_eq=rhs,bounds=(0,None),method="highs-ds")
    if not z.success:
        print(label,"solver status",z.status,z.message); return
    def reconstruct(arr, maxden):
        return [Q(float(x)).limit_denominator(maxden) if abs(x)>1e-10 else Q(0) for x in arr]
    def product(M,x):
        M=M.tocsc(); out=[Q(0)]*M.shape[0]
        for j,q in enumerate(x):
            if q:
                for k in range(M.indptr[j],M.indptr[j+1]):
                    out[M.indices[k]]+=int(M.data[k])*q
        return out
    for limit in (10000,1000000,100000000):
        x=reconstruct(z.x,limit); y=reconstruct(z.eqlin.marginals,limit)
        primal=min(x)>=0 and product(A,x)==rhs
        dual=(all(v<=int(w) for v,w in zip(product(A.T,y),c)) and
              sum(q*b for q,b in zip(y,rhs))==-x[jp])
        if primal and dual: break
    print(label,"p",str(x[jp]),"verified primal/dual",primal,dual,"vs 3/7",
          str(x[jp]-Q(3,7)) if primal else "unverified",
          "per-mask law",{t:str(x[j]) for t,j in js.items() if x[j]},
          "positive set-orbits",sum(bool(q) for q,tag in zip(x,tags) if isinstance(tag[0],int)))
    if primal and x[jp]>=Q(3,7):
        print("  exact coloring scale:",lcm(*(q.denominator for q in x)),
              "before independent thinning to 3/7")

print("triple representatives",triples)
for t in triples:
    solve([0,1],{t}|{m for m in classes if m.bit_count()==4},"both, triple class "+str(t))
for which in ([0],[1],[0,1]):
    solve(which,set(classes),"unrestricted common dihedral law "+str(which))
```
