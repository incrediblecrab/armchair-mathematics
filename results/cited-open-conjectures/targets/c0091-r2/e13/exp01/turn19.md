```python
# Count the entire nonadjacent-twin exclusion from turn 14 as ordinary
# isomorphism classes, subtracting its overlap with the diamond exclusion.
from functools import cache
from itertools import product
from collections import Counter
from math import gcd, comb, factorial
import networkx as nx

# In a bridgeless cubic graph of order >6, a twin pair and its three
# neighbours induce K2,3. If two neighbours have the same exterior
# neighbour the maximal patch is K3,3-e (two twin pairs); otherwise it is
# an isolated K2,3 (one pair). Different maximal patches are disjoint:
# two disjoint pairs cannot share a neighbour without exceeding degree 3,
# unless the pairs are adjacent, in which case they give the K3,3-e case.
# None of their vertices lies in a triangle, so diamonds are disjoint too.
#
# Shrink marked isolated K2,3's to specially coloured cubic vertices A,
# and marked K3,3-e's and diamonds to coloured degree-two vertices M.
# Expansion is unique: both terminals, or all three K2,3 ports, permute
# freely. Parallel edges are legal between two A's: they expand onto
# distinct ports. A parallel pair from A to an ordinary cubic vertex is
# forbidden (the expanded patch would be compound, not isolated).
# Parallel edges at M would force a bridge except in a two-M cycle.
# There are no loops in a bridgeless core with cubic vertices.

@cache
def parts(n,h):
    if not n:return ((),)
    return tuple((a,)+p for a in range(min(n,h),0,-1) for p in parts(n-a,a))

@cache
def types(n):
    def size(p):
        z=1
        for a,b in Counter(p).items():z*=a**b*factorial(b)
        return factorial(n)//z
    return tuple((p,size(p)) for p in parts(n,n))

def orbitchoices(g,j,parallel):
    if not j:return 1
    if not g:return 0
    return comb(g+j-1,j) if parallel else comb(g,j)

@cache
def fixed(Q):
    # (cycle length, residual degree, permits parallel edges to another A)
    if not Q:return 1
    if sum(a*d for a,d,t in Q)%2:return 0
    a,d,t=Q[-1];pool=Counter(Q[:-1]);items=[]
    for key,m in pool.items():
        b,e,s=key;g=gcd(a,b);x,y=b//g,a//g
        lim=min(d//x,e//y)
        if not (s and t):lim=min(lim,g)
        if lim:items.append((key,m,g,x,y,lim))
    def take(i,left,w):
        if not left:
            return w*fixed(tuple(sorted(q for q,m in pool.items() if q[1]
                                        for _ in range(m))))
        if i==len(items):return 0
        key,m,g,x,y,lim=items[i];b,e,s=key
        def alloc(j,avail,h,budget,w):
            if j>lim:
                pool[key]-=h;z=take(i+1,budget,w);pool[key]+=h
                return z
            ans=0;q=(b,e-j*y,s)
            ways=orbitchoices(g,j,t and s)
            for k in range(min(avail,budget//(j*x))+1):
                pool[q]+=k
                ans+=alloc(j+1,avail-k,h+k,budget-k*j*x,
                           w*comb(avail,k)*ways**k)
                pool[q]-=k
            return ans
        return alloc(1,m,0,left,w)
    z=0
    for h in range(1+(0 if a%2 else d if t else 1)):
        for j in range((d-h)//2+1):
            w=orbitchoices((a-1)//2,j,t)
            if w:z+=take(0,d-h-2*j,w)
    return z

# Class labels encode degrees: 1=temporary leaf, 2=midpoint, 3=ordinary
# cubic, 4=A. Multiple groups carrying one label remain distinct colours.
def norm(V):return tuple(sorted((k,n) for k,n in V if n))
@cache
def allgraphs(V):
    if sum(min(d,3)*n for d,n in V)%2:return 0
    den=1
    for d,n in V:den*=factorial(n)
    num=0
    for terms in product(*(types(n) for d,n in V)):
        q=[];w=1
        for (d,n),(p,m) in zip(V,terms):
            q.extend((a,min(d,3),int(d==4)) for a in p);w*=m
        num+=w*fixed(tuple(sorted(q)))
    assert num%den==0
    return num//den

@cache
def L(V):
    ns=tuple(n for d,n in V);s=sum(ns)*allgraphs(V)
    for ws in product(*(range(n+1) for n in ns)):
        if any(ws) and ws!=ns:
            a=norm((d,w) for (d,n),w in zip(V,ws))
            b=norm((d,n-w) for (d,n),w in zip(V,ws))
            s-=L(a)*allgraphs(b)
    return s

@cache
def conn(V):
    if not V:return 0
    ns=[n for d,n in V];s=L(V);g=gcd(*ns)
    for j in range(2,g+1):
        if g%j==0:
            s-=sum(ns)//j*conn(norm((d,n//j) for d,n in V))
    assert s%sum(ns)==0
    return s//sum(ns)

@cache
def comps(n):
    if not n:return ((),)
    return tuple((a,)+p for a in range(1,n+1) for p in comps(n-a))

@cache
def bridgeless(V,root):
    # root means add a distinguished leaf, but require no further bridge.
    # An unrooted bridged graph has a terminal block on <= half its
    # vertices; in the rooted case use a proper block away from the leaf.
    ns=tuple(n for d,n in V);z=sum(ns)
    limit=z-1 if root else z//2
    T=[]
    for ws in product(*(range(min(limit,n)+1) for n in ns)):
        if not 3<=sum(ws)<=limit:continue
        if sum(w for (d,n),w in zip(V,ws) if d>=3)%2!=1:continue
        b=bridgeless(norm((d,w) for (d,n),w in zip(V,ws)),1)
        if b:T.append((ws,b))
    @cache
    def rec(start,left,leaves):
        W=norm([(d,m) for (d,n),m in zip(V,left)]+[(1,m) for m in leaves]+
               ([(1,1)] if root else []))
        ans=conn(W)
        for i in range(start,len(T)):
            ws,b=T[i]
            lim=min(m//w for m,w in zip(left,ws) if w)
            for j in range(1,lim+1):
                ss=tuple(m-j*w for m,w in zip(left,ws))
                for p in comps(j):
                    h=len(p)
                    ans+=(-1)**h*comb(b+h-1,h)*rec(i+1,ss,tuple(sorted(leaves+p)))
        return ans
    return rec(0,ns,())

def core(k,ag,mg):
    if not k and not ag and sum(mg)==2:return 1 # the double-edge cycle
    return bridgeless(norm([(3,k)]+[(4,n) for n in ag]+[(2,n) for n in mg]),0)

def twin_count(n,red):
    # Exactly red diamonds: mark that many in one colour, exclude all
    # other diamonds. Exclude A and B by the same negative-colour formula,
    # then subtract from the count without this latter exclusion. Only
    # terms marking >=1 twin patch survive the subtraction.
    ans=0
    for a in range(n//5+1):
        for b in range((n-5*a)//6+1):
            if not (a or b):continue
            for d in range((n-5*a-6*b)//4-red+1):
                k=n-5*a-6*b-4*(red+d)
                for ap,bp,dp in product(comps(a),comps(b),comps(d)):
                    groups=bp+dp+((red,) if red else ())
                    ans-=(-1)**(len(ap)+len(bp)+len(dp))*core(k,ap,groups)
    assert ans>=0
    return ans

# Independent small-order check: generate simple bridgeless cubic graphs
# via a 2-factor and complementary matching, deduplicate by exact iso.
def brute10():
    bins={};hist=Counter()
    for lens in parts(10,10):
        if min(lens)<3:continue
        es=[];u=0
        for l in lens:
            es.extend(tuple(sorted((u+i,u+(i+1)%l))) for i in range(l));u+=l
        base=set(es)
        def pair(rem,m):
            if not rem:
                G=nx.Graph();G.add_edges_from(es+m)
                if not nx.is_connected(G) or list(nx.bridges(G)):return
                t=any(set(G[u])==set(G[v]) for u in G for v in G if u<v)
                d=sum(len(set(G[u])&set(G[v]))==2 for u,v in G.edges)
                key=(d,t,tuple(sorted(nx.triangles(G).values())))
                arr=bins.setdefault(key,[])
                if not any(nx.is_isomorphic(G,H) for H in arr):
                    arr.append(G);hist[d,t]+=1
                return
            u=min(rem)
            for v in rem-{u}:
                if (u,v) not in base:pair(rem-{u,v},m+[(u,v)])
        pair(set(range(10)),[])
    return hist

h=brute10()
assert sum(h.values())==18
print("independent order-10 enumeration: (diamonds,has twins):",dict(h),flush=True)
for n in (10,14,18,22,26):
    t0,t1=(twin_count(n,d) for d in (0,1))
    print("order; bridgeless with twins and zero / exactly one diamond:",n,t0,t1,flush=True)
    if n==10:assert (t0,t1)==(h[0,True],h[1,True])

# A bipartite graph cannot overlap a diamond, but CAN have nonadjacent
# twins. Do not silently add the bipartite count. Bound its overlap by an
# independent count of marked twins in ordered bipartite adjacency matrices.
# Instead report a strictly disjoint partition, with bipartite graphs not
# specially removed from the remaining bucket. High girth excludes twins.
buckets=(1058582,20881930,13588892,t0,t1,3)
rest=2094480864-sum(buckets)
print("disjoint FF; other bridged; >=2 diamonds; twins at 0/1 diamond; girth>=7; other:",
      *buckets,rest,flush=True)
assert rest==2072540352-13588892-t0-t1-3
```
