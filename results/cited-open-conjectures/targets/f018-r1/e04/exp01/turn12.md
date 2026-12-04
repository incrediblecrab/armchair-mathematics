```python
from functools import cache, reduce
from itertools import combinations
from collections import Counter, defaultdict, deque
from operator import and_
import sympy as sp

@cache
def tris(a,b):
    if b-a<=2: return ((),)
    return tuple(tuple(sorted(L+R+tuple(x for x in ((a,k),(k,b)) if x[1]-x[0]>1)))
                 for k in range(a+1,b) for L in tris(a,k) for R in tris(k,b))
def cross(x,y):
    a,b=x;c,d=y
    return a<c<b<d or c<a<d<b
@cache
def distribute(b,k):
    if not k:return ((),) if not b else ()
    return tuple((i,)+r for i in range(b+1) for r in distribute(b-i,k-1))

# For dual arms (1,1,n-2), switching the rows of the rooted incidence
# transform makes ALL segments ordinary directed links except the single
# link between the two short arms, whose two incidences are both +1.
# A deficient multiset must isolate this exceptional link in a component C
# without the free root. Its signed multiplicity is then exactly sum_C w,
# which must be odd. In C no zero submultiset of a minimal solution can
# use the exceptional link: sum its equations over C. After that link is
# removed, minimality is exactly acyclicity of the ordinary directed flow.
# Enumerate all such integral flows, with NO degree or exponent bound.
def classify(T):
    n=len(T);N=n+3;U=tris(0,N-1);B=sp.zeros(n);nodes=[]
    bd={(0,N-1)}|{(i,i+1) for i in range(N-1)}
    for a,b,c in combinations(range(N),3):
        F=((a,b),(b,c),(a,c))
        if not all(x in bd or x in T for x in F):continue
        nodes.append(tuple(T.index(x) for x in F if x in T))
        for x,y in zip(F,F[1:]+F[:1]):
            if x in T and y in T:
                i,j=T.index(x),T.index(y);B[i,j]+=1;B[j,i]-=1
    root=next(i for i,nd in enumerate(nodes) if len(nd)==3)
    nodes=[nd for i,nd in enumerate(nodes) if i!=root]+[nodes[root]]
    root=n
    inc={i:[k for k,nd in enumerate(nodes) if i in nd] for i in range(n)}
    parent={root:-1};arm={};parentedge={};Q=deque([root])
    while Q:
        u=Q.popleft()
        for e in nodes[u]:
            v=next(x for x in inc[e] if x!=u)
            if v not in parent:
                parent[v]=u;parentedge[v]=e;arm[v]=e if u==root else arm[u];Q.append(v)
    length=Counter(arm.values())
    assert sorted(length.values())==[1,1,n-2]
    A=sp.Matrix([[(1 if length[arm[i]]==1 else -1)*
                  ((1 if e==parentedge[i] else -1) if e in nodes[i] else 0)
                  for e in range(n)] for i in range(n)])
    assert abs(A.det())==1
    W=A*B.inv()
    paths={x:sum(1<<j for j,y in enumerate(T) if cross(x,y)) for t in U for x in t}
    G={};exception=None
    for m in range(1,1<<n):
        deg=[sum(m>>e&1 for e in nd) for nd in nodes]
        if max(deg)>2 or deg.count(1)!=2:continue
        f=list(map(int,A*sp.Matrix([(m>>k)&1 for k in range(n)])))
        ends=[i for i in range(n) if f[i]]
        if len(ends)==1:ends.append(root);f.append(-f[ends[0]])
        i,j=ends
        assert abs(f[i])==abs(f[j])==1
        if f[i]==f[j]:
            assert exception is None and f[i]==1
            exception=(i,j,m)
        else:
            G[i,j]=(m,f[i]);G[j,i]=(m,f[j])
    u,v,special=exception
    H={m:sum(1<<i for i,t in enumerate(U) if any(paths[x]&m==m for x in t))
       for m in set(x[0] for x in G.values())|{special}}
    full=(1<<len(U))-1

    # Unique topological order: choose the smallest current source. Any
    # smaller skipped vertex must receive a predecessor from this or a
    # later step; 'need' remembers these obligations.
    def flows(nodeset,supply):
        assert sum(supply[x] for x in nodeset)==0
        def walk(active,b,need,arcs,host):
            if not active:
                yield arcs,host
                return
            for x in active:
                if x in need or b[x]<0:continue
                rem=tuple(y for y in active if y!=x)
                dest=tuple(y for y in rem if (x,y) in G)
                for fs in distribute(b[x],len(dest)):
                    nb=b.copy();pred=set();new=[];hh=host
                    for y,k in zip(dest,fs):
                        if k:
                            m,sg=G[x,y];pred.add(y);nb[y]+=k
                            new.append((x,y,m*sg,k));hh&=H[m]
                    if not hh:continue
                    nn=(need|{y for y in rem if y<x})-pred
                    if any(not any((y,z) in G for z in rem if z!=y) for y in nn):continue
                    yield from walk(rem,nb,nn,arcs+tuple(new),hh)
        return walk(tuple(sorted(nodeset)),supply,set(),(),full)

    allcounts=[];degrees=Counter();longest=None
    for j in range(n):
        w=tuple(int(a) for a in W[:,j]);cnt=Counter();cov=0
        for mask in range(1,1<<n):
            if not (mask>>u&1 and mask>>v&1):continue
            C=tuple(i for i in range(n) if mask>>i&1)
            k=sum(w[i] for i in C)
            if not k%2:continue
            O=tuple(i for i in range(n+1) if i not in C)
            b=[2*a for a in w]+[0];b[u]-=k;b[v]-=k;b[n]=-sum(b[i] for i in O if i<n)
            external=list(flows(O,b))
            if not external:continue
            for aa,hh in flows(C,b):
                seen={u,v}
                for _ in C:
                    for x,y,_,_ in aa:
                        if x in seen or y in seen:seen.update((x,y))
                if len(seen)!=len(C):continue  # C is the actual component, not a superset.
                for ab,hb in external:
                    host=hh&hb&H[special]
                    if not host:continue
                    d=abs(k)+sum(a[3] for a in aa+ab)
                    cnt[d]+=1;cov|=host
                    if longest is None or d>longest[0]:
                        L=tuple(sorted([special*(1 if k>0 else -1)]*abs(k)+
                                       [m for x,y,m,f in aa+ab for _ in range(f)]))
                        assert tuple(sum((1 if m>0 else -1)*((abs(m)>>i)&1) for m in L)
                                     for i in range(n))==tuple(int(a)*2 for a in B.inv()[:,j])
                        longest=(d,j,L,U[(host&-host).bit_length()-1])
        allcounts.append(sum(cnt.values()));degrees.update(cnt)
        print("rank",n,"direction",T[j],"ALL minimal nonsplits",sum(cnt.values()),
              "degrees",sorted(cnt.items()),"host triangulations",cov.bit_count(),flush=True)
    print("seed",T,"total",sum(allcounts),"degrees",sorted(degrees.items()),"longest",longest,flush=True)
    if n==4:assert allcounts==[6,2,10,10]
    return degrees

classify(((0,2),(0,3),(0,5),(3,5)))
deg=classify(((0,2),(0,3),(0,4),(0,5),(0,7),(5,7)))
assert [deg[k] for k in range(3,9)]==[1,6,33,128,464,1210]
```
