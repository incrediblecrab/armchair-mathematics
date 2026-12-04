```python
# Runs are isolated: include the unlabelled counter in this run.
from functools import cache
from itertools import product
from collections import Counter
from math import gcd, comb, factorial
import networkx as nx

@cache
def parts(n,hi):
    if not n: return ((),)
    return tuple((i,)+p for i in range(min(n,hi),0,-1)
                 for p in parts(n-i,i))

@cache
def types(n):
    def weight(p):
        z=1
        for a,b in Counter(p).items(): z*=a**b*factorial(b)
        return factorial(n)//z
    return tuple((p,weight(p)) for p in parts(n,n))

@cache
def fixed(Q):
    if not Q: return 1
    if sum(a*d for a,d in Q)%2: return 0
    a,d=Q[-1]
    pool=Counter(Q[:-1])
    opts=[]
    for (b,e),m in pool.items():
        g=gcd(a,b)
        x,y=b//g,a//g
        lim=min(g,d//x,e//y)
        if lim: opts.append((b,e,m,g,x,y,lim))
    def take(i,left,mult):
        if left==0:
            rest=tuple(sorted(q for q,m in pool.items() if q[1]
                              for _ in range(m)))
            return mult*fixed(rest)
        if i==len(opts): return 0
        b,e,m,g,x,y,lim=opts[i]
        def assign(j,avail,h,budget,w):
            if j>lim:
                pool[b,e]-=h
                v=take(i+1,budget,w)
                pool[b,e]+=h
                return v
            ans=0
            key=(b,e-j*y)
            for k in range(min(avail,budget//(j*x))+1):
                pool[key]+=k
                ans+=assign(j+1,avail-k,h+k,budget-k*j*x,
                            w*comb(avail,k)*comb(g,j)**k)
                pool[key]-=k
            return ans
        return assign(1,m,0,left,mult)
    return sum(take(0,d-h-2*t,comb((a-1)//2,t))
               for h in range(1+(a%2==0))
               for t in range(min((a-1)//2,(d-h)//2)+1))

@cache
def allgraphs(V):
    if sum(V)%2: return 0
    den=1
    for v in V: den*=factorial(v)
    ans=0
    for terms in product(*(types(v) for v in V)):
        Q=[]; m=1
        for ix,(p,s) in enumerate(terms):
            Q.extend((a,1 if ix else 3) for a in p)
            m*=s
        ans+=m*fixed(tuple(sorted(Q)))
    assert ans%den==0
    return ans//den

@cache
def L(V):
    ans=sum(V)*allgraphs(V)
    for W in product(*(range(v+1) for v in V)):
        if any(W) and W!=V:
            ans-=L(W)*allgraphs(tuple(v-w for v,w in zip(V,W)))
    return ans

@cache
def conn(V):
    g=gcd(*V)
    assert g>0
    s=L(V)
    for j in range(2,g+1):
        if g%j==0:
            W=tuple(v//j for v in V)
            s-=sum(W)*conn(W)
    assert s%sum(V)==0
    return s//sum(V)

# Verify the s=21 closure: replace its degree-two port by K4 minus an
# edge, attaching the two former neighbours to the two diamond terminals.
# The terminal colours coincide for every valid assignment.
words=("0011","0012","0110","0112","0120","0122","0123")
def diamond_mask(k):
    mask=0
    for bit,word in enumerate(words):
        p,q,x,y=map(int,word)
        for a,b in product(range(k),repeat=2):
            if (a!=b and p not in (a,b,x) and q not in (a,b,y)
                and all(len(set(t))==2 for t in
                        ((p,q,b),(p,q,a),(a,b,x),(a,b,y)))):
                mask|=1<<bit
                break
    return mask

F=nx.from_graph6_bytes(b"FFqbG")
D=nx.diamond_graph()
print("diamond masks at four and unrestricted:",diamond_mask(4),diamond_mask(6))
assert diamond_mask(4)==diamond_mask(6)==3
assert not list(nx.bridges(F))
assert not nx.algorithms.isomorphism.GraphMatcher(F,D).subgraph_is_monomorphic()

# For s<=19 use a bridgeless non-FF one-port cap on 24-s vertices.
# An internally bridgeless FF side cannot straddle the join. For the
# diamond closure, an FF side meeting the diamond would contain it all.
for t in range(5,20,2):
    B=(nx.complete_graph(4) if t==5 else nx.complete_bipartite_graph(3,3)
       if t==7 else nx.circular_ladder_graph((t-1)//2))
    u,v=next(iter(B.edges()))
    B.remove_edge(u,v)
    B.add_edges_from([(u,t-1),(v,t-1)])
    assert len(B)==t and sorted(dict(B.degree()).values())==[2]+[3]*(t-1)
    assert not list(nx.bridges(B)) and not nx.is_isomorphic(B,F)
print("checked padding cap orders:",list(range(5,20,2)),flush=True)
# By the supplied order-24 census, each FF-free closure admits four.
# Restrict, choose an exterior colour satisfying the port, and permute
# the two shores' ordered (port,exterior) pairs to (0,1) and (1,0).

@cache
def compositions(n):
    if not n: return ((),)
    return tuple((i,)+p for i in range(1,n+1) for p in compositions(n-i))

@cache
def residual(k,groups):
    return conn((k,)+groups) if k+sum(groups) else 0

def avoid(n,terminal_types,root=0):
    # Contract selected bridgeless terminal blocks to leaves. For b block
    # types of a given size, evaluate the leaf-decoration polynomial at
    # -b. Burnside then weights each invariant subset by (-1) per cycle
    # of selected blocks, so a graph with any eligible block cancels.
    types_=tuple(sorted(terminal_types.items()))
    @cache
    def rec(i,left,groups):
        if i==len(types_):
            return residual(left,tuple(sorted(groups+((1,) if root else ()))))
        s,b=types_[i]
        total=rec(i+1,left,groups)
        for m in range(1,left//s+1):
            for p in compositions(m):
                j=len(p)
                negbin=(-1)**j*comb(b+j-1,j)
                total+=negbin*rec(i+1,left-s*m,tuple(sorted(groups+p)))
        return total
    return rec(0,n,())

# With a distinguished extra leaf, exclude smaller terminal blocks
# away from that leaf to enumerate bridgeless one-port shores.
B={}
for s in range(5,14,2):
    B[s]=avoid(s,B,root=1)
print("bridgeless one-port types:",B,flush=True)

# A bridged cubic graph has a terminal block of odd size <= n/2.
for n in range(8,27,2):
    total=residual(n,())
    bridgeless=avoid(n,{s:b for s,b in B.items() if 2*s<=n})
    ff=total-avoid(n,{7:1})
    other=total-bridgeless-ff
    assert min(bridgeless,other,ff)>=0
    print("order; FF; other bridged; bridgeless; total:",
          n,ff,other,bridgeless,total,flush=True)
    if n==10: assert total-bridgeless==1
    if n==24: assert ff==83077
    if n==26: assert total==2094480864 and ff==1058582
```
