```python
# Count the bipartite shard up to ordinary graph isomorphism, including
# graphs with no automorphism interchanging their two parts.
from functools import cache
from itertools import product, permutations, combinations_with_replacement
from collections import Counter
from math import gcd, comb, factorial
import networkx as nx

@cache
def parts(n,h):
    if n==0: return ((),)
    return tuple((a,)+p for a in range(min(n,h),0,-1) for p in parts(n-a,a))

def weight(p):
    z=1
    for a,m in Counter(p).items(): z*=a**m*factorial(m)
    return factorial(sum(p))//z

# A pair of cycles of lengths a,b gives gcd(a,b) binary matrix-entry
# orbits. Choosing one uses b/g units of row degree and a/g of column
# degree. Choose subsets of orbits and recurse on the remaining cycles.
def consume(a,d,Q,finish):
    pool=Counter(Q)
    items=tuple(pool.items())
    def rec(i,left,w):
        if not left:
            return w*finish(tuple(sorted(x for x,m in pool.items() if x[1]
                                         for _ in range(m))))
        if i==len(items): return 0
        (b,e),m=items[i]
        g=gcd(a,b); x=b//g; y=a//g
        lim=min(g,left//x,e//y)
        def alloc(j,avail,h,budget,mult):
            if j>lim:
                pool[b,e]-=h
                z=rec(i+1,budget,mult)
                pool[b,e]+=h
                return z
            z=0
            for k in range(min(avail,budget//(j*x))+1):
                pool[b,e-j*y]+=k
                z+=alloc(j+1,avail-k,h+k,budget-k*j*x,
                         mult*comb(avail,k)*comb(g,j)**k)
                pool[b,e-j*y]-=k
            return z
        return alloc(1,m,0,left,w)
    return rec(0,d,1)

@cache
def preserve(rows,Q):
    if not rows:return int(not Q)
    return consume(rows[-1],3,Q,lambda r:preserve(rows[:-1],r))

@cache
def swap(Q):
    if not Q:return 1
    a,d=Q[-1]
    # The part-swapping action can be normalized to (i,j)->(j,pi(i)).
    # Inside an a-cycle of pi, offset l is paired with 1-l mod a:
    # floor(a/2) double orbits and, only for odd a, one matching.
    return sum(comb(a//2,t)*consume(a,d-h-2*t,Q[:-1],swap)
               for h in range(1+(a%2))
               for t in range(min(a//2,(d-h)//2)+1))

A=[1]; S=[1]; c=[0]; s=[0]
def multiset_coeff(counts,n):
    arr=[1]+[0]*n
    for i,k in enumerate(counts):
        if i and k:
            old=arr;arr=old[:]
            for j in range(1,n//i+1):
                w=comb(k+j-1,j)
                for t in range(n-i*j+1):arr[t+i*j]+=old[t]*w
    return arr[n]

for n in range(1,14):
    P=parts(n,n); den=factorial(n)
    num=sum(weight(p)*weight(q)*preserve(p,tuple(sorted((b,3) for b in q)))
            for p,q in product(P,repeat=2))
    numS=sum(weight(p)*swap(tuple(sorted((a,3) for a in p))) for p in P)
    assert num%(den*den)==0 and numS%den==0
    A.append(num//(den*den)); S.append(numS//den)
    c.append(A[n]-multiset_coeff(c,n))
    # Swap-invariant multisets consist of self-dual connected types,
    # and equally many copies of both members of each non-self-dual pair.
    exps=s[:]+[0]
    for i in range(1,n//2+1):exps[2*i]+=(c[i]-s[i])//2
    s.append(S[n]-multiset_coeff(exps,n))
    assert 0<=s[n]<=c[n] and (c[n]-s[n])%2==0
    print("order; connected ordered bipartitions; self-dual; ordinary bipartite:",
          2*n,c[n],s[n],(c[n]+s[n])//2)
bip=(c[13]+s[13])//2
assert [(c[i]+s[i])//2 for i in range(3,8)]==[1,1,2,5,13]

# Independently exhaust the bridgeless claw-free shard at 26 and check
# actual colour vectors. Overlapping triangles form a diamond (unless
# the whole graph is K4). Suppress diamond chains between the remaining
# triangles. The kernel is a connected bridgeless cubic multigraph; a
# loop would force a bridge. A pure ring of diamonds has order 0 mod 4.
# Hence 3*t+4*d=26 gives (t,d)=(2,5),(6,2).
def kernels(t):
    D=[3]*t; E=[]; keys=set()
    perms=tuple(permutations(range(t)))
    def fill(u):
        if u==t:
            G=nx.MultiGraph(); G.add_nodes_from(range(t));G.add_edges_from(E)
            if not nx.is_connected(G) or list(nx.bridges(G)):return
            key=min(tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in E))
                    for p in perms)
            if key not in keys:
                keys.add(key);yield key
            return
        need=D[u]
        for nb in combinations_with_replacement(range(u+1,t),need):
            if any(nb.count(v)>D[v] for v in set(nb)):continue
            for v in nb:D[v]-=1;E.append((u,v))
            yield from fill(u+1)
            for v in nb:D[v]+=1;E.pop()
    yield from fill(0)

def decorated(t,d):
    for edges in kernels(t):
        aut=[p for p in permutations(range(t))
             if tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in edges))==edges]
        # Sorting triples also quotients permutations of parallel edges.
        seen=set()
        for inds in combinations_with_replacement(range(len(edges)),d):
            ds=Counter(inds)
            k=min(tuple(sorted((*sorted((p[a],p[b])),ds[i])
                               for i,(a,b) in enumerate(edges))) for p in aut)
            if k not in seen:seen.add(k);yield edges,k

def expand(t,deco):
    G=nx.Graph();nextport=[0]*t
    for u in range(t):nx.add_cycle(G,range(3*u,3*u+3))
    j=3*t
    for u,v,d in deco:
        a=3*u+nextport[u];b=3*v+nextport[v]
        nextport[u]+=1;nextport[v]+=1
        for _ in range(d):
            G.add_edges_from([(a,j),(j,j+1),(j,j+2),(j+1,j+2),
                              (j+1,j+3),(j+2,j+3)])
            a=j+3;j+=4
        G.add_edge(a,b)
    return G

def colour3(G):
    c={}
    def rec():
        if len(c)==len(G):return True
        opts,v=min((tuple(sorted(set(range(3))-{c[u] for u in G[v] if u in c})),v)
                   for v in G if v not in c) if False else min(
            ((set(range(3))-{c[u] for u in G[v] if u in c},v) for v in G if v not in c),
            key=lambda t:(len(t[0]),t[1]))
        for a in sorted(opts):
            c[v]=a
            if rec():return True
            del c[v]
        return False
    assert rec()
    return c

claw=0
for t,d in [(2,5),(6,2)]:
    hist=Counter()
    for edges,k in decorated(t,d):
        G=expand(t,k)
        assert len(G)==26 and nx.is_connected(G) and not list(nx.bridges(G))
        assert set(dict(G.degree).values())=={3} and min(nx.triangles(G).values())>0
        w=colour3(G)
        assert all(w[u]!=w[v] for u,v in G.edges)
        assert all(len({w[u] for u in G[v]})==2 for v in G)
        hist[edges]+=1
    print("kernel vertices, diamonds, kernel decoration counts:",t,d,sorted(hist.values()))
    claw+=sum(hist.values())

# A bipartite graph of girth >=7 has girth >=8, and a radius-three
# expansion from an edge in a cubic graph of girth >=8 needs >=30
# vertices. Thus the three earlier high-girth graphs are disjoint too.
assert 2*sum(2**j for j in range(4))==30
print("disjoint order-26 shards: FF-impossible / other bridged four / bipartite four / "
      "bridgeless claw-free three / girth>=7 four / remaining:",
      1058582,20881930,bip,claw,3,2072540352-bip-claw-3)
```
