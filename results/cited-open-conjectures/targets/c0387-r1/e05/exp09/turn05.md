```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, prod

# An atom (b,p) denotes x^b (x^2-1)^p. The tensor is scaled by 2^grade.
one = (0,0)
unit = {(one,)*4:1}

@cache
def derivative(b,p,j):
    out = Counter()
    for a in range(min(b,j)+1):
        for d in range(min(p,(j-a)//2)+1):
            e = j-a-2*d
            if d+e <= p:
                out[b-a+e,p-d-e] += comb(b,a)*comb(p,d)*comb(p-d,e)*2**e
    return tuple(out.items())

@cache
def diamond(U,V):
    out = Counter()
    for j in range(min(U[0]+2*U[1],V[0]+2*V[1])+1):
        for (f,g),c in derivative(*U,j):
            for (h,i),d in derivative(*V,j):
                out[f+h,g+i+j] += c*d
    return tuple(out.items())

def match(P,Q):
    out = Counter()
    for a,c in P.items():
        for b,d in Q.items():
            for terms in product(*(diamond(u,v) for u,v in zip(a,b))):
                out[tuple(z for z,_ in terms)] += c*d*prod(v for _,v in terms)
    return out

@cache
def split(b,p):
    # [x,y] x^b (x^2-1)^p = (f(x)-f(y))/(x-y).
    out = Counter()
    for i in range(b):
        out[(b-1-i,0),(i,p)] += 1
    for j in range(p):
        out[(b+1,p-1-j),(0,j)] += 1
        out[(b,p-1-j),(1,j)] += 1
    return tuple(out.items())

def share_edge(Q,i,j,h):
    out = Counter()
    for (slack,left,right,child),c in Q.items():
        for (a,b),d in split(slack[0]+child[0],slack[1]+child[1]+1):
            z = [a,None,None,None]
            z[1+i],z[1+j],z[1+h] = left,right,b
            out[tuple(z)] += c*d
    return out

code = {((i,0),(3-i,0),(j,0),(3-j,0)):comb(3,i)*comb(3,j)
        for i in range(4) for j in range(4)}

def children_of(edges):
    children = {}
    for z,edge in enumerate(edges,3):
        children.setdefault(tuple(sorted(edge)),[]).append(z)
    return children

def tree(edges):
    children = children_of(edges)
    def visit(tri,root):
        P = unit
        # The parent handles ALL children of the incoming edge, including siblings.
        axes = [(0,2,1),(1,2,0)] + ([(0,1,2)] if root else [])
        for i,j,h in axes:
            u,v = tri[i],tri[j]
            for z in children.get(tuple(sorted((u,v))),()):
                P = match(P,share_edge(visit((u,v,z),False),i,j,h))
        return P
    return match(code,visit((0,1,2),True))

@cache
def F(p,q):
    return sum((-1)**j*comb(3,j)*comb(p+3-j,3)*comb(q+3-j,3)
               for j in range(min(p,q,3)+1))

def direct_L(edges,k):
    children = children_of(edges)
    @cache
    def branch(u,v,b,c):
        return prod(sum(branch(u,z,b,e)*branch(v,z,c,e) for e in range(k-b-c+1))
                    for z in children.get(tuple(sorted((u,v))),()))
    return sum(F(k-b-c-d,b)*F(c,d)*branch(0,1,b,c)*branch(0,2,b,d)*branch(1,2,c,d)
               for b in range(k+1) for c in range(k-b+1) for d in range(k-b-c+1))

seed = ((0,1),(0,2),(1,2))
for edges in [(), seed, seed+((0,1),(0,1),(0,1)), seed+((0,3),(2,4),(4,7))]:
    s,D = 6+len(edges),10+len(edges)
    P = tree(edges)
    g = [0]*(1+s//2)
    for v,c in P.items():
        assert c>0 and sum(b+2*p for b,p in v)==s
        p = sum(a[1] for a in v)
        g[p] += c*4**p
    assert all(c%(2**s)==0 for c in g)
    g = [c//(2**s) for c in g]
    L = [direct_L(edges,k) for k in range(D+1)]
    h = [sum((-1)**j*comb(D,j)*L[k-j] for j in range(k+1)) for k in range(D+1)]
    for k in range(D+1):
        assert h[k]==sum(c*comb(s-2*p,k-p) for p,c in enumerate(g) if p<=k<=s-p)
    print("edges",edges,"positive atoms",len(P),"exact gamma",g,
          "verified directly through dilation",D,flush=True)
```
