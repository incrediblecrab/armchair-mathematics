```python
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, gcd, prod
from random import Random
import networkx as nx

@cache
def T(n,d):
    if n == 1:
        return (1,0,0,0)
    a = T(n,d-1) if d else (0,0,0,0)
    b = T(n-1,d)
    return tuple(a[k]+(n-1+d)*b[k]-(d*b[k-1] if k else 0) for k in range(4))

@cache
def jet(i,n,s):
    return sum(comb(i,h)*(-d)**h*(n+d)**(i-h)*
               (-1)**k*comb(n,k)*T(n,d)[s-d-h-k]
               for d in range(s+1) for h in range(min(i,s-d)+1)
               for k in range(min(n,s-d-h)+1))

@cache
def f(n):
    v = [1,0,0,0]
    for h in range(1,n+1):
        v = [(n+1-h)*x+(h*v[k-1] if k else 0) for k,x in enumerate(v)]
    return tuple(v)

def det(A):
    A = [row[:] for row in A]
    sign = q = 1
    for i in range(len(A)-1):
        p = next((p for p in range(i,len(A)) if A[p][i]),None)
        if p is None: return 0
        if p != i:
            A[i],A[p] = A[p],A[i]
            sign = -sign
        x = A[i][i]
        for j in range(i+1,len(A)):
            for k in range(i+1,len(A)):
                A[j][k] = (x*A[j][k]-A[j][i]*A[i][k])//q
        q = x
    return sign*A[-1][-1]

@cache
def allocations(r):
    return tuple(tuple(u.count(i) for i in range(r))
                 for u in combinations_with_replacement(range(r),3))

def grouped(J):
    N = tuple(j+1 for j in J)
    r = len(N)
    delta = prod(b-a for a,b in combinations(N,2))
    raw,base = {},{}
    for s in allocations(r):
        K = sorted(n+d for n,d in zip(N,s))
        # Encode sorted padded endpoints by the positions of their three units.
        u = tuple(i for i,(k,n) in enumerate(zip(K,N)) for _ in range(k-n))
        assert len(u)==3
        v = det([[jet(i,n,d) for n,d in zip(N,s)] for i in range(r)])
        raw[u] = raw.get(u,0)+v
        # Reserve the constant Vandermonde part in the same assignment.
        base[u] = base.get(u,0)+delta*prod(f(j)[d] for j,d in zip(J,s))
    return raw,base

def original(J):
    @cache
    def minor(mask):
        if not mask: return (1,0,0,0)
        i = mask.bit_count()-1
        v = [0]*4
        for j,x in enumerate(J):
            if mask>>j&1:
                a,b = f(i+x),minor(mask^(1<<j))
                sign = (-1)**((mask>>(j+1)).bit_count())
                for k in range(4):
                    v[k] += sign*sum(a[h]*b[k-h] for h in range(k+1))
        return tuple(v)
    return minor((1<<len(J))-1)[3]

def capacity(g,moves):
    # A positive group may pay a negative group below it in dominance order.
    # Require at least 3-moves defect positions to remain unchanged as a multiset.
    scale = reduce(gcd,(abs(x) for x in g.values()),0) or 1
    neg = {u:-x//scale for u,x in g.items() if x<0}
    pos = {u:x//scale for u,x in g.items() if x>0}
    demand = sum(neg.values())
    if not demand: return 0,()
    G = nx.DiGraph()
    G.add_nodes_from(('s','z'))
    for u,x in neg.items(): G.add_edge('s',u,capacity=x)
    for v,x in pos.items(): G.add_edge(v,'z',capacity=x)
    for u in neg:
        for v in pos:
            if all(a<=b for a,b in zip(u,v)) and (
                moves==3 or sum(min(u.count(i),v.count(i)) for i in set(u))>=3-moves
            ):
                G.add_edge(u,v,capacity=demand+1)
    val,(left,right) = nx.minimum_cut(G,'s','z')
    if val==demand: return 0,()
    cut = tuple(sorted(u for u in neg if u in left))
    return (demand-val)*scale,cut

rng = Random(260103)
cases = {J for r in range(2,6) for J in combinations(range(11),r)
         if sum(J)+comb(r,2)>=6}
for r in range(2,9):
    for a in (0,5,24,80):
        cases.update(tuple(a+i*h for i in range(r)) for h in (1,2,4,11))
    for _ in range(16):
        a = rng.choice((0,1,5,20))
        j = [a]
        for i in range(r-1):
            j.append(j[-1]+rng.choice((1,1,1,2,3,7,23)))
        cases.add(tuple(j))
cases = sorted(J for J in cases if sum(J)+comb(len(J),2)>=6)
counts = [[0]*4 for _ in range(2)]
witness = {}
fullneg = []
least = None
for ix,J in enumerate(cases):
    raw,base = grouped(J)
    c = sum(raw.values())
    b = sum(base.values())
    if c<0 or ix%31==0 or J in ((0,1,2),(2,3)):
        assert c == original(J)
    if c<0:
        fullneg.append((J,c))
        break
    if b:
        from fractions import Fraction
        item = (Fraction(c,b),J,c,b)
        if least is None or item<least: least=item
    for mode,g in enumerate((raw,{u:x-base[u] for u,x in raw.items()})):
        for moves in (1,2,3):
            missing,cut = capacity(g,moves)
            if not missing:
                counts[mode][moves-1]+=1
                break
            key = (mode,moves)
            if key not in witness:
                witness[key] = (J,missing,cut,c,b)
        else:
            counts[mode][3]+=1

print("column sets:",len(cases),"negative full cubics:",fullneg)
print("minimum moves needed to cover every deficit (1 / 2 / 3 / impossible):")
print("using grouped cubic:",counts[0])
print("after reserving Delta(N)*[t^3]product_j f_j in its own groups:",counts[1])
print("first failed cuts (reserve?, moves) -> (J, uncovered, demanding triples, full cubic, reserve):")
for key,x in sorted(witness.items()): print(key,x)
print("minimum full cubic / nonzero reserve:",least)
```
