```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from time import monotonic
import networkx as nx

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def add(A,x):
    return tuple(m|(((x>>i)&1)<<len(A)) for i,m in enumerate(A))+(x,)

def edge(A,i,j):
    A[i]|=1<<j
    A[j]|=1<<i

def path6(A):
    def go(v,rest,k):
        if k==6: return True
        tail=rest&~A[v]&~(1<<v)
        return any(go(w,tail,k+1) for w in bits(A[v]&rest))
    f=(1<<len(A))-1
    return any(go(i,f^(1<<i),1) for i in range(len(A)))

def connected(A):
    z=1
    while True:
        t=z
        for i in bits(z): t|=A[i]
        if t==z: return z==(1<<len(A))-1
        z=t

def game(F,B,k,domain):
    # Unordered free cop placements; domain is the robber's permitted
    # subgraph. With a parked guard, domain excludes its closed neighborhood.
    n=len(F); T=list(combinations_with_replacement(range(n),k))
    N=[m|1<<i for i,m in enumerate(B)]
    cop=[tuple(bits(m|1<<i)) for i,m in enumerate(F)]
    ix={c:i for i,c in enumerate(T)}
    S=[]
    for c in T:
        s=domain
        for i in c: s&=~(F[i]|1<<i)
        if not s: return False
        S.append(s)
    if k==1: M=cop
    else: M=[tuple({ix[tuple(sorted(q))] for q in product(*(cop[i] for i in c))}) for c in T]
    while True:
        im={}
        for s in set(S):
            z=0
            for i in bits(s): z|=N[i]
            im[s]=z
        U=[im[s] for s in S]; new=[]
        for s,ds in zip(S,M):
            for j in ds:
                s&=U[j]
                if not s: return False
            new.append(s)
        if new==S: return True
        S=new

def graph(A):
    g=nx.Graph()
    g.add_nodes_from(range(len(A)))
    g.add_edges_from((i,j) for i,m in enumerate(A) for j in bits(m) if i<j)
    return g

atlas=defaultdict(list)
for g in nx.graph_atlas_g():
    if len(g)>=4 and nx.is_connected(g):
        A=tuple(sum(1<<j for j in g[i]) for i in range(len(g)))
        if not path6(A) and game(A,A,1,(1<<len(A))-1): atlas[len(A)].append(A)

# Independent small-residual replay for BOTH outer anchor branches. At a
# maximum-degree v, a residual of size <=12 in a minimum counterexample
# must be connected and resist two roamers. Recover all possible residuals
# rather than assuming a supplied type list. For a parentless 3-cop type
# J use its own maximum-degree h. Every component of J-N[h] must resist
# one cop: otherwise collapse that component to h. If the smaller
# projection needs 3 cops, deleting just one non-cut vertex in the
# component already gives a connected 3-cop parent (the projection is
# still a retract). Otherwise one cop parks at h and the other clears it.
# The same argument for one redundant vertex implies every neighbor of h
# needs a nonempty trace. A deletable vertex in a component exists by
# taking the last vertex of a spanning-tree extension from the projection.
def anchors_fit(n,d):
    cycle=2*(n-6)<=6*(d-2) and n>=6
    shapes=[(a,b) for a in range(1,d+1) for b in range(a,d+1)
            if a+b<=n and (d+1)*(a+b)-2*a*b>=n]
    return cycle,shapes

def component_fail(F,B,minsize):
    full=(1<<len(F))-1
    for i,m in enumerate(F):
        rem=full&~(m|1<<i); must=rem&~B[i]
        while rem&must:
            z=fr=(rem&must)&-(rem&must)
            while fr:
                nb=0
                for j in bits(fr): nb|=B[j]
                fr=nb&rem&~z; z|=fr
            if z.bit_count()<minsize: return True
            rem&=~z
    return False

def discriminate(F,B):
    for i,m in enumerate(B):
        for j,q in enumerate(F):
            if i!=j and not m&~(q|1<<i|1<<j): return False
    return True

def ginvariant(A):
    colors=tuple(m.bit_count() for m in A)
    for _ in range(3):
        q=tuple((colors[i],tuple(sorted(colors[j] for j in bits(m)))) for i,m in enumerate(A))
        uniq={v:i for i,v in enumerate(sorted(set(q)))}
        colors=tuple(uniq[v] for v in q)
    return tuple(sorted(q))

def catalog(n,parents,seconds):
    start=monotonic(); deadline=start+seconds
    L=Counter(); found=[]; buckets=defaultdict(list); bydeg={}; unfinished=False
    def save(A):
        key=ginvariant(A)
        g=graph(A)
        if any(nx.is_isomorphic(g,b) for b in buckets[key]): return
        buckets[key].append(g); found.append(A)
    full=(1<<n)-1
    for A in parents:
        for m in range(1,1<<len(A)):
            J=add(A,m)
            if path6(J): continue
            L['P6-free parent extensions']+=1
            if game(J,J,2,full): save(J)
    parentcount=len(found)
    for d in range(3,n-4):
        cy,bc=anchors_fit(n,d)
        if not cy and not bc: continue
        r=n-1-d
        if not 4<=r<=7:
            print("uncovered residual size",n,d,r,flush=True)
            unfinished=True; continue
        # r<8 ensures that only one resistant component is possible.
        startL=L.copy()
        for U in atlas[r]:
            if monotonic()>deadline: unfinished=True; break
            cap=[d-m.bit_count() for m in U]
            if min(cap)<0: continue
            H=add(U,0); dom=(1<<r)-1; sat=sum(1<<i for i,v in enumerate(cap) if not v)
            rows=[]
            for x in range(1,1<<r):
                if x&sat or x.bit_count()+1>d: continue
                A=add(H,x|1<<r)
                if not path6(A) and game(A,A,1,dom): rows.append(x)
            if not rows: continue
            L['inner types with viable trace']+=1
            opts={}
            for i,x in enumerate(rows):
                for y in rows[i:]:
                    A=add(H,x|1<<r)
                    o=sum(1<<e for e in (0,1) if not path6(add(A,y|1<<r|(e<<(r+1)))))
                    opts[x,y]=opts[y,x]=o
            # Canonicalize multiset orbits before inspecting partial edges.
            gu=graph(U)
            autos=[tuple(a[i] for i in range(r)) for a in nx.isomorphism.GraphMatcher(gu,gu).isomorphisms_iter()]
            transforms=[{x:sum(1<<p[i] for i in bits(x)) for x in rows} for p in autos]
            def walk(q,first,slots,F,B,cap):
                if len(q)==d:
                    if any(tuple(sorted(g[x] for x in q))<q for g in transforms): return
                    L['incidence orbits']+=1
                    if not discriminate(F,B) or component_fail(F,B,4): return
                    if not game(F,B,1,dom): return
                    L['root parked survives']+=1
                    def fill(F,B):
                        if monotonic()>deadline: return
                        F=F[:]; B=B[:]
                        for i,m in enumerate(F):
                            if m.bit_count()>d: return
                            if m.bit_count()==d:
                                for j in bits(B[i]&~m): B[j]&=~(1<<i)
                                B[i]=m
                        if not discriminate(F,B) or component_fail(F,B,4): return
                        opt=[(i,j) for i in range(r+1,n) for j in bits(B[i]&~F[i]) if j>i]
                        if not opt:
                            L['completions']+=1
                            if not path6(F) and game(F,F,2,full): save(tuple(F))
                            return
                        if len(opt)>3 and not game(F,B,2,full): return
                        i,j=max(opt,key=lambda p:F[p[0]].bit_count()+F[p[1]].bit_count())
                        bb=B[:]; bb[i]&=~(1<<j); bb[j]&=~(1<<i)
                        fill(F,bb)
                        ff=F[:]; edge(ff,i,j); fill(ff,B)
                    fill(F,B)
                    return
                if monotonic()>deadline: return
                if sum(cap)<d-len(q): return
                for a in range(first,len(rows)):
                    x=rows[a]
                    if any(cap[i]<=0 for i in bits(x)): continue
                    O=[opts[x,y] for y in q]
                    if not all(O): continue
                    forced=x|(1<<r)|sum(1<<(r+1+i) for i,o in enumerate(O) if o==2)
                    if forced.bit_count()>d or any(F[i].bit_count()>=d for i in bits(forced)): continue
                    poss=forced|sum(1<<(r+1+i) for i,o in enumerate(O) if o==3)
                    walk(q+(x,),a,slots-1,list(add(F,forced)),list(add(B,poss)),
                         [v-((x>>i)&1) for i,v in enumerate(cap)])
            walk((),0,d,list(H),list(H),cap)
        bydeg[d]=dict(L-startL)
        if monotonic()>deadline: unfinished=True; break
    print("residual catalog",n,"parent-extended iso classes",parentcount,
          "all resistant iso classes",len(found),"complete",not unfinished,"ledger",dict(L),
          "by maximum degree",bydeg,"seconds",round(monotonic()-start,2),flush=True)
    return found,not unfinished

allcat={}; parents=[]
# Start at the independently known minimum order of a 3-cop graph, ten.
# Delta<=2 is impossible for a three-cop graph; Delta>=n-4 leaves <4
# antineighbors. The dominating-anchor bound separately eliminates the
# only low-degree case whose residual might be too large for the atlas.
for n,sec in ((10,25),(11,50),(12,115)):
    parents,ok=catalog(n,parents,sec)
    allcat[n]=parents
    print("residual adjacency masks, n",n,parents,flush=True)
    if not ok: break

# For any outer anchor (not necessarily induced if biclique), take
# a maximum-degree v and one neighbor x. The robber, with v parked,
# cannot leave G-N[v]. Test both x's incidence to the residual and the
# full two-roamer game; no assumptions on any other edges incident to x.
for r,cores in allcat.items():
    bytype=[]; led=Counter()
    for U in cores:
        H=add(U,0); rows=[]
        for m in range(1,1<<r):
            A=add(H,m|1<<r)
            if path6(A): continue
            led['P6-free x traces']+=1
            if game(A,A,2,(1<<r)-1): rows.append(m)
        bytype.append(tuple(rows)); led['cores with viable trace']+=bool(rows)
    print("unrestricted outer anchor, residual size",r,"ledger",dict(led),
          "surviving trace counts",list(map(len,bytype)),
          "actual traces",[(i,q) for i,q in enumerate(bytype) if q],
          "digest",sha256(repr((cores,bytype)).encode()).hexdigest(),flush=True)
```
