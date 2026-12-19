```python
# Count and discharge the entire bridgeless shard with at least two diamonds.
# Count ordinary graph isomorphism classes, not choices of a marked pair.
from functools import cache
from itertools import product, permutations, combinations
from collections import Counter
from math import gcd, comb, factorial
import networkx as nx

K=range(4)
# Both diamond terminals get w; its two central vertices need distinct
# colours other than w containing both prescribed exterior colours.
D=nx.Graph([(0,2),(0,3),(1,2),(1,3),(2,3)])
for w,x,y in product(K,repeat=3):
    if w in (x,y):continue
    assert any(all(len(set(t))==2 for t in ((a,b,x),(a,b,y),(w,w,b),(w,w,a)))
               for a,b in permutations(set(K)-{w},2))
# Adjacent diamonds: choose different terminal colours across their join
# from the two lists at the opposite shore. Count all labelled contexts.
lists=[tuple(a for a in K if a!=p and len({a,i,j})==2)
       for p,i,j in product(K,repeat=3) if p not in (i,j)]
choices=Counter(sum(a!=b for a,b in product(X,Y)) for X,Y in product(lists,repeat=2))
assert min(choices)>0
print("adjacent diamonds: distinct terminal choices / local contexts:",dict(choices),flush=True)

# Nonadjacent diamonds: shrink each to a degree-two vertex, add an edge
# between them. The result is simple bridgeless cubic of order 20, hence
# four-colourable by the supplied census. Simplicity: if a diamond had
# coincident exterior neighbours, their third edge would be a bridge.
# Lift by giving both terminals their shrunken vertex's colour.
# Adjacent diamonds: replace the pair by K3,3 minus an edge, obtaining a
# simple bridgeless cubic graph of order 24. Restrict its four-colouring
# to the opposite shore. Its two exterior ports are distinct (otherwise
# a bridge), and the list test above extends it over the original pair.
cap=nx.complete_bipartite_graph(3,3);cap.remove_edge(0,3)
assert not list(nx.bridges(cap)) and sorted(dict(cap.degree()).values())==[2,2,3,3,3,3]

# Count connected, bridgeless, simple mixed-valence graphs: degree-three
# vertices, groups of coloured degree-two vertices, and temporary leaves.
@cache
def parts(n,h):
    if not n:return ((),)
    return tuple((a,)+p for a in range(min(n,h),0,-1) for p in parts(n-a,a))

@cache
def types(n):
    def weight(p):
        z=1
        for a,b in Counter(p).items():z*=a**b*factorial(b)
        return factorial(n)//z
    return tuple((p,weight(p)) for p in parts(n,n))

@cache
def fixed(Q):
    if not Q:return 1
    if sum(a*d for a,d in Q)%2:return 0
    a,d=Q[-1];pool=Counter(Q[:-1]);items=[]
    for (b,e),m in pool.items():
        g=gcd(a,b);x,y=b//g,a//g
        lim=min(g,d//x,e//y)
        if lim:items.append((b,e,m,g,x,y,lim))
    def take(i,left,w):
        if not left:
            return w*fixed(tuple(sorted(q for q,m in pool.items() if q[1]
                                        for _ in range(m))))
        if i==len(items):return 0
        b,e,m,g,x,y,lim=items[i]
        def alloc(j,avail,h,budget,w):
            if j>lim:
                pool[b,e]-=h;v=take(i+1,budget,w);pool[b,e]+=h
                return v
            ans=0
            for k in range(min(avail,budget//(j*x))+1):
                key=(b,e-j*y);pool[key]+=k
                ans+=alloc(j+1,avail-k,h+k,budget-k*j*x,
                           w*comb(avail,k)*comb(g,j)**k)
                pool[key]-=k
            return ans
        return alloc(1,m,0,left,w)
    return sum(take(0,d-h-2*j,comb((a-1)//2,j))
               for h in range(1+(a%2==0))
               for j in range(min((a-1)//2,(d-h)//2)+1))

def norm(Q):return tuple(sorted((d,n) for d,n in Q if n))
@cache
def allgraphs(V):
    if sum(d*n for d,n in V)%2:return 0
    den=1
    for d,n in V:den*=factorial(n)
    num=0
    for ts in product(*(types(n) for d,n in V)):
        Q=[];w=1
        for (d,n),(p,m) in zip(V,ts):
            Q.extend((a,d) for a in p);w*=m
        num+=w*fixed(tuple(sorted(Q)))
    assert num%den==0
    return num//den

@cache
def L(V):
    ns=tuple(n for d,n in V);s=sum(ns)*allgraphs(V)
    # Distinct groups of equal sizes remain distinct in this sum.
    for ws in product(*(range(n+1) for n in ns)):
        if any(ws) and ws!=ns:
            a=norm((d,w) for (d,n),w in zip(V,ws))
            b=norm((d,n-w) for (d,n),w in zip(V,ws))
            s-=L(a)*allgraphs(b)
    return s

@cache
def conn(V):
    if not V:return 0
    ns=[n for d,n in V];g=gcd(*ns);s=L(V)
    for j in range(2,g+1):
        if g%j==0:
            s-=sum(ns)//j*conn(norm((d,n//j) for d,n in V))
    assert s%sum(ns)==0
    return s//sum(ns)

@cache
def comps(n):
    if n==0:return ((),)
    return tuple((j,)+p for j in range(1,n+1) for p in comps(n-j))

def midnorm(ms):return tuple(sorted(x for x in ms if x))
@cache
def no_bridge(k,mid,root):
    # root=1 means append a distinguished leaf. Require no internal bridge
    # after its removal. Exclude every smaller bridgeless terminal block
    # on the far side of the leaf. Unrooted, a smallest terminal block
    # uses at most half the vertices. It has odd positive cubic count.
    total=k+sum(mid);limit=total-1 if root else total//2
    T=[]
    for a in range(1,k+1,2):
        for ws in product(*(range(n+1) for n in mid)):
            if 3<=a+sum(ws)<=limit:
                b=no_bridge(a,midnorm(ws),1)
                if b:T.append((a,ws,b))
    @cache
    def rec(start,left,ms,leaves):
        V=norm([(3,left)]+[(2,n) for n in ms]+[(1,n) for n in leaves]
               +([(1,1)] if root else []))
        ans=conn(V)
        for i in range(start,len(T)):
            a,ws,b=T[i]
            mmax=min([left//a]+[n//w for n,w in zip(ms,ws) if w])
            for m in range(1,mmax+1):
                r=left-a*m;ss=tuple(n-w*m for n,w in zip(ms,ws))
                for p in comps(m):
                    # Evaluation at -b weights each automorphism cycle
                    # of marked terminal blocks by -b, not each block.
                    h=len(p)
                    ans+=(-1)**h*comb(b+h-1,h)*rec(i+1,r,ss,tuple(sorted(leaves+p)))
        return ans
    return rec(0,k,mid,())

# In a connected cubic graph other than K4, diamonds are vertex-disjoint.
# Shrinking marked diamonds to coloured degree-two vertices is bijective:
# expand each vertex into a diamond, whose terminals are interchangeable.
# With n=2 mod 4 and n>=10 the shrunken graph cannot be a pure diamond
# ring; a parallel edge to a cubic vertex would imply an original bridge.
def diamond_hist(n):
    h=[]
    for red in range(n//4+1):
        s=0
        # Choose exactly red distinguished diamonds as one colour. Forbid
        # any others by evaluating the extra diamond-colour count at -1.
        # For a fixed orbit of red sets the stabilizer's subset sum cancels
        # unless no diamond remains. Thus this counts *exactly* red, once.
        for t in range(n//4-red+1):
            k=n-4*(red+t)
            for p in comps(t):
                ms=midnorm(((red,) if red else ())+p)
                s+=(-1)**len(p)*no_bridge(k,ms,0)
        assert s>=0;h.append(s)
    return h

for n,expected in [(10,18),(14,480),(18,39866),(22,7187627),(26,2072540352)]:
    h=diamond_hist(n)
    print("order; bridgeless counts by exact number of diamonds:",n,h,flush=True)
    assert sum(h)==expected
cert=sum(h[2:])
# All 51 previously counted bridgeless claw-free graphs at 26 have either
# two or five diamonds; none of the bipartite or girth>=7 graphs has one.
remaining=2072540352-245627-3-cert
print("disjoint order-26 shards: FF impossible / other bridged four / bipartite four / "
      "girth>=7 four / bridgeless >=2 diamonds four / remainder:",
      1058582,20881930,245627,3,cert,remaining)
assert 1058582+20881930+245627+3+cert+remaining==2094480864
```
