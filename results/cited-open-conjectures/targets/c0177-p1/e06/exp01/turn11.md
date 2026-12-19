```python
from itertools import combinations, product
from collections import Counter, deque
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Amplify the strongest pair overlap found: can k connected copies require
# 3k D's while a 3-packing of only k vertices hits ALL seed copies?
def make(n):
    g = [set() for _ in range(5+n)]
    def edge(u,v):
        assert u!=v and v not in g[u]
        g[u].add(v); g[v].add(u)
    for start,h in ((0,5),(5,n)):
        for i in range(h): edge(start+i,start+(i+1)%h)
    regions = [set(range(5)),set(range(5,5+n))]
    for i in range(5):
        a=len(g); g.extend(set() for _ in range(4))
        for u,v in ((0,2),(0,3),(1,2),(1,3),(2,3)): edge(a+u,a+v)
        edge(i,a); edge(5+(2*i)%5,a+1)
        for r in range(2): regions[r].update((a+r,a+2,a+3))
    free=[]; anchors=[]
    for j in range(5,n):
        a=len(g); g.extend(set() for _ in range(3))
        edge(a,a+1); edge(a+1,a+2); edge(a+2,a); edge(5+j,a)
        anchors.append(a); free.extend((a+1,a+2))
        regions[1].update((a,a+1,a+2))
    return g,regions,anchors,free

def distances(g):
    pairs=[]
    for i in range(len(g)):
        ds={i:0}; q=deque([i])
        while q:
            u=q.popleft()
            if ds[u]==3: continue
            for v in g[u]:
                if v not in ds: ds[v]=ds[u]+1; q.append(v)
        pairs.extend((i,j,d) for j,d in ds.items() if i<j)
    return pairs

def check(w,pairs):
    return all(w[i]!=w[j] or d>(1,1,2,3)['ABCD'.index(w[i])] for i,j,d in pairs)

def formula(N,pairs):
    x=lambda i,c:4*i+c+1
    F=[[x(i,c) for c in range(4)] for i in range(N)]
    for i in range(N):
        F.extend([-x(i,c),-x(i,b)] for c,b in combinations(range(4),2))
    for i,j,d in pairs:
        F.extend([-x(i,c),-x(j,c)] for c,h in enumerate((1,1,2,3)) if d<=h)
    return F

def model(H,N):
    M=set(H.get_model())
    return ''.join(next('ABCD'[c] for c in range(4) if 4*i+c+1 in M) for i in range(N))

def profiles(n):
    g,S,anc,free=make(n); N=len(g); ds=distances(g)
    bad={(i,j) for i,j,d in ds}
    hist=Counter(); ex=None; tight=None
    with Solver(name='g4',bootstrap_with=formula(N,ds)) as H:
        for k in range(4):
            for D in combinations(range(N),k):
                if any(p in bad for p in combinations(D,2)): continue
                hit=all(not U.isdisjoint(D) for U in S)
                ass=[4*i+4 if i in D else -4*i-4 for i in range(N)]
                ok=H.solve(assumptions=ass)
                assert not ok or hit
                hist[k,'pack']+=1; hist[k,'hit']+=int(hit); hist[k,'extend']+=int(ok)
                if not ok: continue
                w=model(H,N); assert check(w,ds)
                if ex is None: ex=(D,w)
                # With both private anchors C and all free ports low, arbitrary
                # external matchings reduce to alternating even low-colour cycles.
                neutral=H.solve(assumptions=ass+[4*a+3 for a in anc]+
                                [-4*u-3 for u in free]+[-4*u-4 for u in free])
                if neutral:
                    hist[k,'neutral']+=1
                    w=model(H,N); assert check(w,ds)
                    if tight is None: tight=(D,w)
    print("base",5,n,"k : (#3-packings,#hitting both seeds,#extending,#neutral-extending)",
          [(k,tuple(hist[k,t] for t in ('pack','hit','extend','neutral'))) for k in range(4)],
          "first optimum",ex,"first optimum neutral",tight,flush=True)
    assert ex is not None and len(ex[0])==3
    return tight

profiles(5)
opt=profiles(7)
g,S,anc,free=make(7); N=len(g)
if opt is None:
    for k in range(4,9):
        ds=distances(g)
        F=formula(N,ds)+CardEnc.atmost([4*i+4 for i in range(N)],k,top_id=4*N,
                                      encoding=EncType.seqcounter).clauses
        with Solver(name='g4',bootstrap_with=F) as H:
            if H.solve(assumptions=[4*a+3 for a in anc]+[-4*u-3 for u in free]+[-4*u-4 for u in free]):
                w=model(H,N); assert check(w,ds)
                opt=(tuple(i for i,c in enumerate(w) if c=='D'),w)
                print("first neutral minimum",k,opt,flush=True)
                break

def glue(k,links):
    h=[{j*N+v for v in b} for j in range(k) for b in g]
    used=set()
    for u,v in links:
        assert u%N in free and v%N in free and u!=v and u not in used and v not in used
        assert v not in h[u]
        h[u].add(v); h[v].add(u); used.update((u,v))
    assert max(map(len,h))==3
    return h

def allseeds(h):
    tri={frozenset((i,j,k)) for i,b in enumerate(h) for j in b for k in b&h[j]}
    nontri=set(range(len(h)))-set().union(*tri)
    cores=list(tri)
    while nontri:
        u=nontri.pop(); q=[u]
        for x in q:
            new=h[x]&nontri; nontri-=new; q.extend(new)
        U=frozenset(q)
        if len(U)>=5 and len(U)%2 and all(len(h[x]&U)==2 for x in U): cores.append(U)
    seeds=[]
    for U in cores:
        parts=[]
        for x in U:
            out=h[x]-U
            if len(out)!=1: break
            v=next(iter(out)); T=frozenset({v}|(h[v]-{x}))
            if T not in tri or T&U or any(T&W for W in parts): break
            parts.append(T)
        else: seeds.append(frozenset.union(U,*parts))
    return set(seeds)

def lift(k,links,w):
    h=glue(k,links); ds=distances(h)
    expected={frozenset(j*N+i for i in U) for j in range(k) for U in S}
    assert allseeds(h)==expected
    # The first diamond's centre lies in both seeds, far from every join.
    trans={j*N+14 for j in range(k)}
    assert all(not trans.isdisjoint(U) for U in expected)
    assert not any(i in trans and j in trans for i,j,d in ds)
    z=list(w*k); graph={j*N+u:[] for j in range(k) for u in free}
    for u,v in links+[(j*N+a+1,j*N+a+2) for j in range(k) for a in anc]:
        graph[u].append(v); graph[v].append(u)
    seen=set()
    for u in graph:
        if u in seen: continue
        seen.add(u); q=[u]; z[u]='A'
        for i in q:
            for j in graph[i]:
                if j not in seen:
                    seen.add(j); z[j]='B' if z[i]=='A' else 'A'; q.append(j)
                else: assert z[i]!=z[j]
    assert check(z,ds)
    return ''.join(z)

def pairings(rest):
    if not rest: yield []; return
    a=rest[0]
    for j,b in enumerate(rest[1:],1):
        if a//N==b//N and b in g[a%N] and a//N==0: continue
        if a//N==b//N and b%N in g[a%N]: continue
        for tail in pairings(rest[1:j]+rest[j+1:]): yield [(a,b)]+tail

if opt is not None:
    for k in (1,2):
        ct=0
        for L in pairings(tuple(j*N+u for j in range(k) for u in free)):
            if k==2 and all(u//N==v//N for u,v in L): continue
            lift(k,L,opt[1]); ct+=1
        print("all connected simple cubic completions, labelled blocks",k,"checked",ct,flush=True)
    for k in (3,5,11):
        L=[(j*N+free[2+i],((j+1)%k)*N+free[i]) for j in range(k) for i in (0,1)]
        w=lift(k,L,opt[1])
        print("cubic ring",k,"order",len(w),"all-seed hitting minimum",k,
              "actual D lower/upper",3*k,w.count('D'),flush=True)

# Independently find a PERIOD-ONE exact 3-D colouring if the neutral
# template was not optimal. Enforce periodicity in a full three-block ring;
# the radius-three checks then also apply on every longer ring.
L=[(j*N+free[2+i],((j+1)%3)*N+free[i]) for j in range(3) for i in (0,1)]
h=glue(3,L); ds=distances(h); F=formula(3*N,ds)
for j in (1,2):
    for i in range(4*N):
        F.extend(([-i-1,j*4*N+i+1],[i+1,-j*4*N-i-1]))
F+=CardEnc.atmost([4*i+4 for i in range(N)],3,top_id=12*N,encoding=EncType.seqcounter).clauses
with Solver(name='g4',bootstrap_with=F) as H:
    ok=H.solve()
    if ok:
        w=model(H,3*N); assert check(w,ds) and w==w[:N]*3
        print("period-one optimal cubic ring block",w[:N],"free ports",free,
              "D locations",[i for i,c in enumerate(w[:N]) if c=='D'],flush=True)
    else: print("period-one optimal cubic ring template infeasible",flush=True)
```
