```python
import itertools as I, time, base64, zlib
from collections import Counter, defaultdict
from operator import itemgetter
import networkx as nx
from pysat.solvers import Glucose4

t0=time.monotonic()
def edge(u,v): return (min(u,v),max(u,v))
def multi(E):
    g=nx.MultiGraph()
    g.add_edges_from(E)
    return g

def kernels():
    level=[((0,0),(0,1),(1,1)),((0,1),)*3]
    yield 2,level
    for m in (4,6,8,10):
        a,b=m-2,m-1
        buckets=defaultdict(list)
        out=[]
        def add(E):
            E=tuple(sorted(edge(x,y) for x,y in E))
            g=multi(E)
            local={v:(g.number_of_edges(v,v),tuple(sorted(len(d) for d in g[v].values()))) for v in g}
            key=tuple(sorted(tuple(sorted((d,local[v]) for v,d in D.items()))
                             for _,D in nx.all_pairs_shortest_path_length(g)))
            if any(nx.is_isomorphic(g,h) for h in buckets[key]): return
            buckets[key].append(g)
            out.append(E)
        for E in level:
            for i,(u,v) in enumerate(E):
                R=E[:i]+E[i+1:]
                add(R+((u,a),(a,b),(a,b),(b,v)))
                add(R+((u,a),(v,a),(a,b),(b,b)))
                for j in range(i+1,len(E)):
                    x,y=E[j]
                    add(E[:i]+E[i+1:j]+E[j+1:]+((u,a),(v,a),(x,b),(y,b),(a,b)))
        level=sorted(out)
        yield m,level

def placements(E):
    starts={}
    lo=[]
    ties=[]
    for i,(u,v) in enumerate(E):
        starts.setdefault((u,v),i)
        other=i>starts[u,v]
        if other: ties.append((i-1,i))
        lo.append(2 if u==v else int(other))
    r=5-sum(lo)
    if r<0: return
    g=multi(E)
    perms={tuple(starts[edge(f[u],f[v])]+i-starts[u,v] for i,(u,v) in enumerate(E))
           for f in nx.algorithms.isomorphism.MultiGraphMatcher(g,g).isomorphisms_iter()}
    perms.discard(tuple(range(len(E))))
    images=[itemgetter(*p) for p in perms]
    for extra in I.combinations_with_replacement(range(len(E)),r):
        L=lo.copy()
        for i in extra: L[i]+=1
        if any(L[i]>L[j] for i,j in ties): continue
        L=tuple(L)
        if all(L<=f(L) for f in images): yield L

def cap(m,E,L):
    A=[[] for _ in range(m+5)]
    t=m
    for (u,v),d in zip(E,L):
        path=(u,*range(t,t+d),v)
        t+=d
        for a,b in zip(path,path[1:]):
            A[a].append(b)
            A[b].append(a)
    assert t==len(A) and all(len(set(row))==len(row) and i not in row
                             and len(row)==(3 if i<m else 2) for i,row in enumerate(A))
    return A

ORD=[(0,)+s for s in I.permutations(range(1,5)) if s[0]<s[-1]]
PAT=sorted((p for p in I.product(range(4),repeat=5) if all(p[i]!=p[i-1] for i in range(5))
            and tuple(dict.fromkeys(p))==tuple(range(len(set(p))))),key=lambda p:(-len(set(p)),p))
RB=tuple(range(5))

def cnf(A,k):
    F=[]
    nxt=len(A)*k
    for v,row in enumerate(A):
        X=tuple(range(v*k+1,(v+1)*k+1))
        F.append(X)
        F.extend((-a,-b) for a,b in I.combinations(X,2))
        for w in row:
            if w>v: F.extend((-a,-(a+(w-v)*k)) for a in X)
        if len(row)==1: continue
        u,w,z=(q*k+1 for q in row)
        F.extend((-u-c,-w-c,-z-c) for c in range(k))
        F.append((nxt+1,nxt+2,nxt+3))
        for a,b in ((u,w),(u,z),(w,z)):
            nxt+=1
            F.extend((-nxt,-a-c,b+c) for c in range(k))
    return F

def close(A,o):
    n=len(A)-5
    B=[r.copy() for r in A]
    for i,j in enumerate(o): B[n+j].extend((n+o[i-1],n+o[(i+1)%5]))
    return B

def assumptions(n,k,o,p):
    ass=[]
    for i,j in enumerate(o):
        a,b=p[i-1],p[(i+1)%5]
        ass.append(1+k*(n+j)+p[i])
        ban=(a,) if a==b else (d for d in range(k) if d not in (a,b))
        ass.extend(-(1+k*(n-5+j)+d) for d in ban)
    return ass

def witness(s,k,B):
    M=s.get_model()
    c=[next(d for d in range(k) if M[k*v+d]>0) for v in range(len(B))]
    assert all(c[v] not in {c[w] for w in row} and len({c[w] for w in row})==2
               for v,row in enumerate(B))
    return c

def proof(B,w):
    F=cnf(B,4)
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        assert not s.solve()
        P=s.get_proof()
    print("HIT adjacency",B,"five",w,"four CNF clauses",len(F),"DRAT lines",len(P),flush=True)
    print("DRAT",base64.b64encode(zlib.compress(('\n'.join(P)+'\n').encode())).decode(),flush=True)
    raise SystemExit

def scan(m,stream,full):
    n=m+5
    todo=[(o,assumptions(n,5,o,RB),[assumptions(n,4,o,p) for p in PAT]) for o in ORD]
    stats=Counter()
    profiles=Counter()
    num=0
    best=(11,None)
    for kernel_id,L,A in stream:
        assert len(A)==n
        for j in range(5): A[n-5+j].append(n+j)
        A.extend([[n-5+j] for j in range(5)])
        with Glucose4(bootstrap_with=cnf(A,4)) as s4, Glucose4(bootstrap_with=cnf(A,5)) as s5:
            for o,a5,all4 in todo:
                if not s5.solve(assumptions=a5):
                    stats[0]+=1
                    continue
                B=close(A,o)
                w=witness(s5,5,B)
                assert [w[n+j] for j in o]==list(RB)
                mask=0
                for i,a4 in enumerate(all4):
                    if s4.solve(assumptions=a4):
                        c=witness(s4,4,B)
                        assert tuple(c[n+j] for j in o)==PAT[i]
                        mask|=1<<i
                        if not full: break
                if not mask: proof(B,w)
                stats[(mask&-mask).bit_length()]+=1
                if full:
                    pair=((mask&31).bit_count(),(mask>>5).bit_count())
                    profiles[pair]+=1
                    if sum(pair)<best[0]:
                        best=(sum(pair),(kernel_id,L,o,mask,B,w))
        num+=1
    print("cap order",n,"types",num,"rainbow feasible",12*num-stats[0],"0=rainbow UNSAT, else first four-pattern",sorted(stats.items()),flush=True)
    if full:
        print("all-pattern profile (#four-class,#three-class):",sorted(profiles.items()),flush=True)
        print("fewest patterns; example (kernel ID, subdivisions, cycle order, mask, closed adjacency, rainbow witness):",best,flush=True)
    print("seconds",round(time.monotonic()-t0,1),flush=True)
    return num

# For m=0 the only cap is C5. For m>0 the five degree-two ports are exactly
# the subdivision vertices of a connected cubic multigraph.
scan(0,[(0,(),[[(v-1)%5,(v+1)%5] for v in range(5)])],True)
for m,es in kernels():
    print("kernel vertices",m,"types",len(es),flush=True)
    def stream():
        for j,E in enumerate(es):
            for L in placements(E):
                yield j,L,cap(m,E,L)
    n=scan(m,stream(),m<=8)
    if m<=8: assert n=={2:6,4:52,6:536,8:6374}[m]
print("NO HIT",flush=True)
```
