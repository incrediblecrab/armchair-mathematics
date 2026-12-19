```python
from itertools import product, combinations_with_replacement
from functools import cache
from time import monotonic
from collections import deque
import networkx as nx
from pysat.solvers import Solver
from pysat.card import ITotalizer
from pysat.formula import IDPool

def v(r,i): return 9*r+i%9
E=[]
for i in range(9):
    u,m,p,q=[v(r,i) for r in range(4)]
    w,b,c=v(0,i+1),v(2,i+1),v(3,i+1)
    E.extend(tuple(sorted(e)) for e in (
        (u,m),(u,p),(u,q),(m,p),(m,q),(p,36),(q,37),
        (p,b),(q,c),(m,w),(m,b),(m,c)))
def pair(u,w): return (u,w) if u<w else (w,u)
eid={e:j for j,e in enumerate(E)}
ALL=(1<<38)-1
A=[0]*38
for u,w in E:
    A[u]|=1<<w
    A[w]|=1<<u
def bits(b):
    while b:
        x=b&-b
        yield x.bit_length()-1
        b-=x
P=[]
for h,d,s in product(range(9),[1,-1],range(2)):
    perm=[v(r^s if r>=2 else r,h+d*i-(r==1 and d==-1))
          for r in range(4) for i in range(9)]+[36+s,37-s]
    P.append([eid[pair(perm[u],perm[w])] for u,w in E])
C=[]
def dfs(path,b):
    u=path[-1]
    if len(path) in (3,5,7) and path[1]<u and A[u]>>path[0]&1:
        C.append(tuple(eid[pair(x,y)] for x,y in zip(path,path[1:]+path[:1])))
    if len(path)<7:
        for i in bits(A[u]&~b&(-2<<path[0])):
            dfs(path+[i],b|1<<i)
for i in range(38): dfs([i],1<<i)
assert len(C)==2412

def misfun(N):
    @cache
    def f(m):
        if not m: return 0
        u=min(bits(m),key=lambda j:(N[j]&m).bit_count())
        return 1+max(f(m&~(N[j]|1<<j)) for j in bits((N[u]&m)|1<<u))
    return f
hm=misfun(A)
assert hm(ALL)==13

# Exact IS cuts on one 3-sector projection, valid also on the whole ring.
def localcuts():
    n=36
    port=sorted({i for e in E[:n] for i in e})
    outside=ALL^sum(1<<i for i in port)
    fixed=[0]*38
    for u,w in E[n:]:
        fixed[u]|=1<<w
        fixed[w]|=1<<u
    inc={i:[] for i in port}
    for j,(u,w) in enumerate(E[:n]):
        inc[w].append((1<<u,1<<j))
    cuts={}
    def rec(k,U,left,F):
        if k==len(port):
            val=U.bit_count()+hm(left)-1
            if val>=13: cuts[F]=max(cuts.get(F,0),val)
            return
        u=port[k]
        rec(k+1,U,left,F)
        if not fixed[u]&U:
            g=F
            for b,e in inc[u]:
                if U&b: g|=e
            rec(k+1,U|1<<u,left&~A[u],g)
    rec(0,0,outside,0)
    return sorted(cuts.items(),key=lambda z:z[0].bit_count())
LC=localcuts()

def check(lens):
    G=nx.Graph()
    G.add_nodes_from(range(38))
    N=[0]*38
    for j,l in lens.items():
        u,w=E[j]
        N[u]|=1<<w
        N[w]|=1<<u
        z=len(G)
        nx.add_path(G,[u]+list(range(z,z+l-1))+[w])
    f=misfun(N)
    alpha=f(ALL)
    R=sum(l//2 for l in lens.values())
    og=float("inf")
    for root in G:
        q=deque([(root,0)])
        dist={(root,0):0}
        while q:
            u,p=q.popleft()
            for w in G[u]:
                key=w,p^1
                if key not in dist:
                    dist[key]=1+dist[u,p]
                    q.append(key)
        og=min(og,dist.get((root,1),float("inf")))
    assert nx.check_planarity(G)[0] and og>=9 and 3*len(G)>7*(alpha+R)
    print("HIT: (u,v,length)",[(*E[j],l) for j,l in lens.items()],
          "alpha(H),R,odd girth,n(G),alpha(G),margin",alpha,R,og,len(G),
          alpha+R,3*len(G)-7*(alpha+R),flush=True)

def experiment(a,bounds):
    cap=113-7*a
    d=38-2*a
    s=Solver(name="cadical195")
    pool=IDPool(start_from=109)
    def pos(e): return 1+eid[e]
    # Minimize the retained edge set at fixed alpha bound. Every surviving
    # edge vw is then alpha-critical. On an induced path u-v-w, a witness
    # for deleting vw contains v,w; if there is no private neighbor of u
    # outside N[v] union N[w], substituting u for v contradicts criticality.
    gat={}
    for v0 in range(38):
        for u,w in product(bits(A[v0]),repeat=2):
            if w==u: continue
            c=[-pos(pair(u,v0)),-pos(pair(w,v0))]
            if pair(u,w) in eid: c.append(pos(pair(u,w)))
            for z in bits(A[u]&~((1<<v0)|(1<<w))):
                terms=[pos(pair(u,z))]
                for x in (v0,w):
                    if pair(x,z) in eid: terms.append(-pos(pair(x,z)))
                terms=tuple(sorted(terms))
                if len(terms)==1: c.append(terms[0]); continue
                if terms not in gat:
                    g=gat[terms]=pool.id()
                    for lit in terms: s.add_clause([-g,lit])
                c.append(gat[terms])
            s.add_clause(c)
    small=[]
    for f,level in LC:
        if level<a or any(f&g==g for g in small): continue
        if len(small)<1000: small.append(f)
        js=list(bits(f))
        for shift in range(9):
            s.add_clause([1+(j+12*shift)%108 for j in js])
    L={}
    T=[]
    for j in range(108):
        old=0
        for h in range(3):
            if h>=cap:
                L[j,h]=j+1
                continue
            t,z=pool.id(),pool.id()
            T.append(t)
            L[j,h]=z
            for cl in [[-t,j+1],[-z,j+1],[-z,-t],[-(j+1),t,z]]:
                s.add_clause(cl)
            if old: s.add_clause([-t,old])
            old=t
    tri=[]
    for c in C:
        B=(7-len(c))//2
        if len(c)==3:
            z=pool.id()
            s.add_clause([z]+[-1-j for j in c])
            tri.append(z)
        if cap<=B: s.add_clause([-1-j for j in c])
        else:
            for t in combinations_with_replacement(range(len(c)),B):
                s.add_clause([-L[j,t.count(i)] for i,j in enumerate(c)])
    # Full lex leader for retention only; no invariance assumption.
    for p in P[1:]:
        prev=0
        for j,k in enumerate(p):
            if j==k: continue
            g=[] if not prev else [-prev]
            x,y=j+1,k+1
            s.add_clause(g+[x,-y])
            prev=pool.id()
            s.add_clause(g+[x,y,prev])
            s.add_clause(g+[-x,-y,prev])
    tots=[]
    def total(xs,ub):
        z=ITotalizer(lits=xs,ubound=ub,top_id=pool.top)
        s.append_formula(z.cnf.clauses)
        pool.top=z.top_id
        tots.append(z)
        return z.rhs
    rt=total(T,cap)
    dt=total([-j for j in range(1,109)],108-9*d+2*cap)
    ft=total(tri,2*cap//3)
    known=set()
    for b,seconds in bounds:
        # Lemma 1 gives m_H+2b >= 9d: an edge transversal of G
        # yields an independent set of size >= (n_G-|B|)/2.
        # Also at least 2m_H-144 triangular faces survive in H; at most
        # 2b/3 can survive because each needs three units of stretch.
        need=9*d-2*b
        if 3*max(0,2*need-144)>2*b:
            print("excluded by triangle/edge count",a,b,flush=True)
            continue
        ass=[-rt[b],-dt[108-need],-ft[2*b//3]]
        start=monotonic()
        models=0
        status=None
        while monotonic()-start<seconds:
            s.conf_budget(3000)
            status=s.solve_limited(assumptions=ass)
            if status is None: continue
            if not status: break
            M=set(s.get_model())
            keep=[j for j in range(108) if j+1 in M]
            N=[0]*38
            for j in keep:
                u,w=E[j]
                N[u]|=1<<w
                N[w]|=1<<u
            f=misfun(N)
            val=f(ALL)
            if val<=a:
                check({j:1+2*sum(L[j,h] not in M for h in range(3)) for j in keep})
                return True
            m=ALL
            chosen=0
            while chosen.bit_count()<a+1:
                u=min(bits(m),key=lambda j:(N[j]&m).bit_count())
                j=max(bits((N[u]&m)|1<<u),
                      key=lambda x:(f(m&~(N[x]|1<<x)),-(A[x]&chosen).bit_count()))
                chosen|=1<<j
                m&=~(N[j]|1<<j)
            cut=[j for j,(u,w) in enumerate(E) if chosen>>u&chosen>>w&1]
            for p in P:
                cl=tuple(sorted(1+p[j] for j in cut))
                if cl not in known:
                    known.add(cl)
                    s.add_clause(cl)
            f.cache_clear()
            models+=1
            status=None
        print("a,b,status,models,cumulative IS cuts,seconds",a,b,
              "UNSAT" if status is False else "open",models,len(known),
              round(monotonic()-start,1),flush=True)
        if status is False and b==cap: break
    s.delete()
    for z in tots: z.delete()
    return False

for a,points in [(13,[(15,1),(16,15),(18,15),(20,15),(22,18)]),
                 (14,[(7,1),(8,15),(10,15),(12,15),(15,18)]),
                 (15,[(2,15),(4,15),(6,15),(8,18)]),
                 (16,[(0,15),(1,20)])]:
    if experiment(a,points): break
```
