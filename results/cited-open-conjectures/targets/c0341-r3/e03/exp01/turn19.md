```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter, deque
from fractions import Fraction
from math import lcm, gcd
from time import monotonic
import networkx as nx
import numpy as np

# Turn 18 intersected guarantees from DIFFERENT hexagonal caps. Keep each
# disk's joint law mask instead. Also retain its unit antipodal chords:
# gluing an external 4-path across such a chord creates a seam 5-cycle.
start=monotonic()
sizes=(4,6,7)
def edge(a,b): return min(a,b),max(a,b)
P=tuple(sum(1<<j for j in c) for c in combinations(range(5),2))
palette=[{a:sum(1<<p[j] for j in range(5) if a>>j&1) for a in P}
         for p in permutations(range(5))]
def ok(a,b,l):
    return not(a&b) if l==1 else bool(a&b) if l==2 else a!=b
laws={}; cols={}; images={}; di={}
for n in sizes:
    L=set()
    def visit(w):
        if len(w)==n:
            if not w[-1]&w[0]:
                L.add(tuple(sorted(sum(1<<i for i,a in enumerate(w) if a>>j&1)
                                   for j in range(5))))
            return
        for a in P:
            if not w or not w[-1]&a: visit(w+(a,))
    visit(())
    laws[n]=sorted(L)
    cols[n]=[tuple(sum(1<<j for j,m in enumerate(l) if m>>i&1) for i in range(n))
             for l in laws[n]]
    images[n]=np.array([[[p[a] for a in c] for p in palette] for c in cols[n]],np.uint8)
    di[n]=[]
    for s,r in product((-1,1),range(n)):
        p=tuple((s*i+r)%n for i in range(n))
        def move(x): return sum(1<<p[i] for i in range(n) if x>>i&1)
        pi=[laws[n].index(tuple(sorted(map(move,l)))) for l in laws[n]]
        di[n].append((p,pi))
def change(mask,p): return sum(1<<j for i,j in enumerate(p) if mask>>i&1)

def short(n,E,ends=None):
    adj=[set() for _ in range(n)]
    for a,b in E: adj[a].add(b); adj[b].add(a)
    out=set()
    def dfs(w):
        u=w[-1]
        if ends is None:
            if len(w)>=3 and w[0] in adj[u] and w[1]<u:
                out.add(tuple(sorted(edge(w[i-1],w[i]) for i in range(len(w)))))
        elif u==ends[1]:
            out.add(tuple(edge(a,b) for a,b in zip(w,w[1:])))
            return
        if len(w)<5:
            for v in adj[u]:
                if v not in w and (ends is not None or v>w[0]): dfs(w+(v,))
    for u in range(n) if ends is None else ends[:1]: dfs((u,))
    return out

@lru_cache(None)
def triang(i,j):
    if j==i+1: return ((),)
    return tuple(a+b+((i,k,j),) for k in range(i+1,j)
                 for a in triang(i,k) for b in triang(k,j))
oid={}; reps=[]
for t in product(P,repeat=3):
    if t not in oid:
        j=len(reps); reps.append(t)
        for p in palette: oid[tuple(p[a] for a in t)]=j
tri=tuple(combinations(range(3),2))
Ls=[t for t in product((1,2,3),repeat=3) if sum(t) not in (3,5)]
inv=dict(zip(Ls,[24576,5120,7168,26624,22528,516,772,91,234,644,
                 370,422,24832,17152,5248,2168,3240,4736,10544,23520]))
lib={}
for L in Ls:
    F=dict(zip(tri,L))
    base=sum(1<<j for j,t in enumerate(reps) if all(ok(t[a],t[b],l) for (a,b),l in F.items()))
    D={base:()}
    for S in product((1,2,3),repeat=3):
        G={**F,**{(i,3):l for i,l in enumerate(S)}}
        if any(sum(G[e] for e in c) in (3,5) for c in short(4,G)): continue
        t=sum(1<<j for j,w in enumerate(reps) if base>>j&1 and
              any(all(ok(a,b,l) for b,l in zip(w,S)) for a in P))
        D.setdefault(t,S)
    lib[L]=D
assert sum(map(len,lib.values()))==27

@lru_cache(None)
def capseeds(n,lower):
    rim={edge(i,(i+1)%n) for i in range(n)}
    seeds={}
    for faces in triang(0,n-1):
        ed=[tuple(combinations(f,2)) for f in faces]
        H=set().union(*ed); chords=sorted(H-rim); cycles=short(n,H)
        orbit=[[oid[tuple(c[i] for i in f)] for c in cols[n]] for f in faces]
        for ls in product((1,2,3),repeat=len(chords)):
            E=dict.fromkeys(rim,1); E.update(zip(chords,ls))
            if any(sum(E[e] for e in c) in (3,5) for c in cycles): continue
            ch=sum(1<<a for (a,b),l in E.items() if n==6 and b-a==3 and l==1)
            L=[tuple(E[e] for e in es) for es in ed]
            choices=[(inv[a],) if lower else tuple(lib[a]) for a in L]
            for ts in product(*choices):
                m=sum(1<<j for j in range(len(cols[n])) if
                      all(t>>o[j]&1 for t,o in zip(ts,orbit)))
                if (ch,m) in seeds: continue
                G=dict(E); nxt=n
                if not lower:
                    for f,a,t in zip(faces,L,ts):
                        S=lib[a][t]
                        if S:
                            G.update({edge(i,nxt):l for i,l in zip(f,S)}); nxt+=1
                    if any(sum(G[e] for e in c) in (3,5) for c in short(nxt,G)): continue
                seeds[ch,m]=('cap',n,tuple((*e,l) for e,l in sorted(G.items())))
    return seeds

@lru_cache(None)
def rows(k):
    out=[]
    def f(w):
        if len(w)==k:
            if w[0]+w[-1] not in (2,4): out.append(w)
        else:
            for x in (1,2,3):
                if not w or x+w[-1] not in (2,4): f(w+(x,))
    f(())
    return np.array(out,np.int8)

def bridges(n,m,w):
    a=b=0; es=[]
    for z in w:
        es.append((a,n+b))
        if z: a=(a+1)%n
        else: b=(b+1)%m
    return es
def bracelet(w):
    return min(t[i:]+t[:i] for t in (w,w[::-1]) for i in range(len(w)))

rels={}; words={}; metadata={}
for n,m in product(sizes,repeat=2):
    k=n+m; rs=rows(k); pw=3**np.arange(k,dtype=np.int32)
    ws=words[n,m]=sorted({bracelet(tuple(int(i in a) for i in range(k)))
                           for a in combinations(range(k),n)})
    rim={edge(i,(i+1)%n) for i in range(n)}|{edge(n+j,n+(j+1)%m) for j in range(m)}
    tab=np.zeros((len(laws[n]),n,m,4,len(laws[m]),2),np.uint64)
    for j,c in enumerate(cols[n]):
        for a,b in product(range(n),range(m)):
            x=images[m][:,:,b]
            for l,y in enumerate(((x&c[a])==0,(x&c[a])!=0,x!=c[a]),1):
                buf=np.zeros((len(laws[m]),128),np.uint8); buf[:,:120]=y
                tab[j,a,b,l]=np.packbits(buf,axis=1,bitorder="little").view("<u8")
    RA=[]; MD=[]; total=0
    for wid,w in enumerate(ws):
        es=bridges(n,m,w); ix={e:i for i,e in enumerate(es)}
        H=rim|set(es); good=np.ones(len(rs),bool)
        for i,e in enumerate(es):
            if ix[e]!=i: good &= rs[:,i]==rs[:,ix[e]]
        def lengths(path,r):
            ids=[ix[e] for e in path if e in ix]
            return len(path)-len(ids)+r[:,ids].sum(axis=1)
        for c in short(k,H):
            d=lengths(c,rs); good &= (d!=3)&(d!=5)
        r=rs[good]; total+=len(r)
        if not len(r): continue
        A=np.zeros((len(r),len(laws[n])+1),np.uint16)
        if m==6:
            for b in range(3):
                for path in short(k,H,(n+b,n+b+3)):
                    A[:,-1] |= (lengths(path,r)==4).astype(np.uint16)<<b
        for j in range(len(laws[n])):
            y=np.full((len(r),len(laws[m]),2),np.iinfo(np.uint64).max,np.uint64)
            for i,(a,b) in enumerate(es): y &= tab[j,a,b-n][r[:,i]]
            A[:,j]=np.any(y!=0,axis=2).astype(np.uint16)@(1<<np.arange(len(laws[m]),dtype=np.uint16))
        a,ids=np.unique(A,axis=0,return_index=True)
        RA.append(a); MD.extend((wid,int(z)) for z in (r[ids]-1)@pw)
    a,ids=np.unique(np.concatenate(RA),axis=0,return_index=True)
    rels[n,m]=a; metadata[n,m]=[MD[i] for i in ids]
    print("outer/inner, eligible profiles, distinct transfer+4-path signatures:",
          n,m,total,len(a),flush=True)

def closure(lower):
    best=defaultdict(dict); todo=deque()
    def put(n,ch,mask,recipe,depth):
        for p,pi in di[n]:
            c=change(ch,[min(p[i],p[i+3]) for i in range(3)]) if n==6 else 0
            t=change(mask,pi); D=best[n,c]
            if any(s&t==s for s in D): continue
            for s in list(D):
                if s&t==t: del D[s]
            D[t]=(('perm',p,recipe),depth)
            todo.append((n,c,t))
    for n in sizes:
        for (c,t),r in capseeds(n,lower).items(): put(n,c,t,r,0)
    checked=0
    while todo and monotonic()-start<210:
        m,ch,t=todo.popleft()
        if t not in best[m,ch]: continue
        r,d=best[m,ch][t]; checked+=1
        for n in sizes:
            A=rels[n,m]; keep=np.flatnonzero((A[:,-1]&ch)==0)
            x=((A[keep,:-1]&t)!=0).astype(np.uint16)@(1<<np.arange(len(laws[n]),dtype=np.uint16))
            vals,ids=np.unique(x,return_index=True)
            for v,i in sorted(zip(vals,ids),key=lambda q:int(q[0]).bit_count()):
                wid,z=metadata[n,m][keep[i]]
                put(n,0,int(v),('layer',n,m,wid,z,r),d+1)
    print("Mode",("common recursive invariant" if lower else "exact 27 traces"),
          "fixed point",not todo,"processed",checked)
    for (n,c),D in sorted(best.items()):
        print(" rim",n,"unit-antipode mask",c,"minimal law-mask sizes",
              sorted(Counter(t.bit_count() for t in D).items()),
              "depths",sorted(set(d for r,d in D.values())))
    H=best[7,0]
    bad=[(a,b) for a,b in combinations(sorted(H),2) if not a&b]+([(0,0)] if 0 in H else [])
    print("Heptagon oriented minima",sorted(H),"disjoint unordered minima",len(bad),
          "minimum shared labeled laws",min((a&b).bit_count() for a in H for b in H),flush=True)
    return H,bad,not todo

H,bad,complete=closure(False)

# Build explicit expanded graphs and a tree of vertex bags for exceptional
# pairs. Local independent-set distributions with all separator probabilities
# matched are equivalent to a global distribution by conditional coupling.
def certify(ra,rb):
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    g=nx.Graph(); bags=[]; parent=[]
    def vertex():
        u=len(g); g.add_node(u); return u
    def bag(vs,par):
        i=len(bags); bags.append(tuple(sorted(set(vs)))); parent.append(par); return i
    def paths(es,labels,k):
        for a,b,l in es:
            u,v=labels[a],labels[b]
            path=[u]+[vertex() for _ in range(l-1)]+[v]
            nx.add_path(g,path)
            if l>1: bag(path,k)
    def disk(rec,rim,par):
        if rec[0]=='perm':
            _,p,r=rec; disk(r,[rim[j] for j in p],par); return
        if rec[0]=='cap':
            _,n,es=rec
            labels=rim+[vertex() for _ in range(1+max(max(a,b) for a,b,l in es)-n)]
            paths(es,labels,bag(labels,par)); return
        _,n,m,wid,z,r=rec
        inner=[vertex() for _ in range(m)]; labels=rim+inner
        k=bag(labels,par); es=[]
        for a,b in bridges(n,m,words[n,m][wid]):
            z,d=divmod(z,3); es.append((a,b,d+1))
        paths([(*e,l) for e,l in dict(((a,b),l) for a,b,l in es).items()],labels,k)
        for ring in (rim,inner): nx.add_cycle(g,ring)
        disk(r,inner,k)
    rim=[vertex() for _ in range(7)]; root=bag(rim,-1)
    nx.add_cycle(g,rim); disk(ra,rim,root); disk(rb,rim,root)
    plan,embedding=nx.check_planarity(g); assert plan
    cover=nx.Graph()
    for a,b in g.edges:
        for i in (0,1): cover.add_edge((a,i),(b,1-i))
    og=min(nx.shortest_path_length(cover,(u,0),(u,1)) for u in g)
    if og!=7: return ("ineligible",og)
    Is=[]
    for vs in bags:
        masks=[0]
        for u in vs:
            adj=sum(1<<v for v in g[u])
            masks.extend([s|(1<<u) for s in masks if not adj&s])
        Is.append(masks)
    offs=np.cumsum([0]+list(map(len,Is))).tolist(); tc=offs[-1]
    I=[]; J=[]; V=[]; rhs=[]
    def eq(items,b):
        i=len(rhs); rhs.append(b)
        for j,v in items: I.append(i); J.append(j); V.append(v)
    eq([(j,1) for j in range(offs[1])],1)
    for u in g:
        k=next(k for k,vs in enumerate(bags) if u in vs)
        eq([(offs[k]+j,1) for j,s in enumerate(Is[k]) if s>>u&1]+[(tc,-1)],0)
    for k,p in enumerate(parent[1:],1):
        sep=sum(1<<u for u in set(bags[k])&set(bags[p]))
        rows_=defaultdict(list)
        for b,sgn in ((p,1),(k,-1)):
            for j,s in enumerate(Is[b]): rows_[s&sep].append((offs[b]+j,sgn))
        for row in rows_.values(): eq(row,0)
    A=coo_matrix((V,(I,J)),shape=(len(rhs),tc+1)).tocsr()
    obj=np.zeros(tc+1); obj[-1]=-1
    sol=linprog(obj,A_eq=A,b_eq=rhs,method='highs-ds')
    assert sol.success
    q=lambda x:Fraction(float(x)).limit_denominator(10000000)
    if sol.x[-1]>=0.4-1e-8:
        x={j:q(sol.x[j]) for j in np.flatnonzero(sol.x)}
        sums=[Fraction(0)]*len(rhs)
        for i,j,v in zip(I,J,V):
            if j in x: sums[i]+=v*x[j]
        if sums!=rhs or min(x.values())<0 or x[tc]<Fraction(2,5):
            return ("unverified numerical solution",len(g))
        return ("exact feasible",len(g),str(x[tc]))
    w=[max(Fraction(0),q(v)) for v in sol.eqlin.marginals[1:1+len(g)]]
    den=lcm(*(x.denominator for x in w)); w=[int(x*den) for x in w]
    div=gcd(*w); w=[x//div for x in w]
    neigh=[sum(1<<v for v in g[u]) for u in g]
    @lru_cache(None)
    def mw(s):
        if not s: return 0
        u=max((u for u in g if s>>u&1),key=lambda u:(s&neigh[u]).bit_count())
        t=s^(1<<u); return max(mw(t),w[u]+mw(t&~neigh[u]))
    W=sum(w); A=mw(sum(1<<u for u in g if w[u]))
    assert 2*W>5*A
    print("COUNTEREXAMPLE edges",sorted(edge(a,b) for a,b in g.edges),
          "clockwise rotations",embedding.get_data(),"odd girth",og,
          "weights",w,"W",W,"A",A,flush=True)
    return ("strict separator",W,A)

if bad:
    results=Counter()
    for a,b in bad:
        if monotonic()-start>264: break
        res=certify(H[a][0],H[b][0])
        results[res]+=1
        if res[0]=='strict separator': break
    print("Actual representative pair LP results:",dict(results),"of",len(bad),flush=True)
if complete and not bad and monotonic()-start<190:
    closure(True)
print("Seconds",round(monotonic()-start,1))
```
