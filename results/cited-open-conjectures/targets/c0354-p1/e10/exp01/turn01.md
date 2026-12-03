```python
from math import comb, factorial
from fractions import Fraction
from functools import cache
from collections import Counter
import base64, zlib

d, s, limit = 13, 6, 486
layers = [(a, b) for a in range(s) for b in range(s-a)]
tops = [(r, e) for r in range(s+1) for e in range(2)]
L = lambda m, r: sum(comb(m, i) for i in range(r+1))

@cache
def products(p, q):
    return tuple(2*L(p+2*r, r)*L(q+12-2*r, 6-r) for r in range(7))

# Interior layer bounds use only the supplied results at slack <= 9.
def H(a, b):
    if not (a or b):
        return 2**d
    if a*b == 0:
        t = 2*max(a,b)
        return 2*L(d-1, (d-1-t)//2)
    u = s-a-b
    return max(2*L(2*a+2*j, j)*L(2*b+2*(u-j), u-j)
               for j in range(u+1))

coeff = tuple(sum(H(a,b)*factorial(6-a)//factorial(b)
                  for a,b in layers if a+b == 6-j) for j in range(1,7))
print("H rows in (a,b) order:", [[H(a,b) for b in range(6-a)] for a in range(6)])
print("cutoff coefficients:", coeff)
for x in (481,482):
    print("R", x, sum(Fraction(c, x**j) for j,c in enumerate(coeff,1)))

# In a fixed middle rank k, membership additionally implies uniform
# t-intersection. Compute its bound by the complete intersection theorem.
@cache
def rank_cap(a,b,k):
    t = max(2*a, 2*k-d+2*b)
    if t > k:
        return 0
    if t <= 0 or 2*k-d >= t:
        return comb(d,k)
    def C(m,j):
        return comb(m,j) if 0 <= j <= m else 0
    return max(sum(C(t+2*i,j)*C(d-t-2*i,k-j)
                   for j in range(t+i, min(k,t+2*i)+1))
               for i in range(min(k-t,(d-t)//2)+1))

# Branch 0 has no sextic; branch 1+2*r+e has exactly T(r,e).
ranks = [[[0]*(d+1) for _ in layers] for _ in range(15)]
actual_tops = set()
for S in range(1<<d):
    P = [(S & ((1<<j)-1)).bit_count() for j in range(d+1)]
    k = P[-1]
    h = max(2*u-j for j,u in enumerate(P))
    for r in range(7):
        if h >= max(2*r, 2*k+2*(6-r)-d):
            actual_tops.add((r,S,6-r))
    for i,(a,b) in enumerate(layers):
        if h < max(2*a,2*k+2*b-d):
            continue
        ranks[0][i][k] += 1
        for t,(r,e) in enumerate(tops,1):
            j = 2*r+e
            # For a prefix trace [j], the pair-witness maximum occurs at j.
            if P[j] >= max(a+r, k+j+b+6-r-d):
                ranks[t][i][k] += 1
assert actual_tops == {(r,(1<<(2*r+e))-1,6-r) for r,e in tops}
caps = [tuple(min(H(a,b),sum(min(c,rank_cap(a,b,k)) for k,c in enumerate(row)))
              for (a,b),row in zip(layers,table)) for table in ranks]
print("self-passing types:",sum(map(sum,ranks[0]))+len(actual_tops))
print("branch cap vectors (lower layers only):")
for i,v in enumerate(caps):
    print(i,v)

@cache
def binoms(n):
    return tuple(comb(n,k) for k in range(7))

def bounds(p,q):
    xp,yq = binoms(p),binoms(q)
    W = tuple(xp[a]*yq[b] for a,b in layers)
    upper = [sum(x*y for x,y in zip(caps[0],W))]
    for i,(r,e) in enumerate(tops,1):
        v = xp[r]*yq[6-r]
        upper.append(v+sum(x*y for x,y in zip(caps[i],W)) if v else 0)
    return upper

tree = bytearray()
leaves = Counter()
residue = []
near = []
def visit(x,X,y,Y):
    # Clip only the two bounds impossible anywhere on the triangular domain.
    X,y = min(X,Y), max(y,x)
    if X<x or Y<y:
        tree.extend(b'-')
        return
    U = bounds(X,Y)
    B = max(products(x,y))
    if max(U) <= B:
        tree.extend(b'C')
        leaves['rectangles'] += 1
        leaves['pairs cleared'] += sum(Y-max(i,y)+1 for i in range(x,X+1))
        return
    if x==X and y==Y:
        mask = sum(1<<i for i,u in enumerate(U) if u>B)
        residue.append((x,y,mask))
        vals = sorted(products(x,y),reverse=True)
        near.append((Fraction(vals[0]-vals[1],vals[0]),x,y,mask,vals[0],vals[1]))
        tree.extend(b'U')
        return
    if X-x >= Y-y:
        tree.extend(b'P')
        m=(x+X)//2
        visit(x,m,y,Y)
        visit(m+1,X,y,Y)
    else:
        tree.extend(b'Q')
        m=(y+Y)//2
        visit(x,X,y,m)
        visit(x,X,m+1,Y)

visit(2,limit,2,limit)
assert leaves['pairs cleared']+len(residue)==limit*(limit-1)//2
print("rectangle pruning:",dict(leaves),"unresolved pairs:",len(residue))
print("unresolved branches by index:",
      [sum(bool(m&(1<<i)) for _,_,m in residue) for i in range(15)])
print("closest unresolved product splits (p,q,branch mask,best,runner-up):")
for _,*v in sorted(near)[:20]:
    print(*v)
print("rectangle certificate, preorder P/Q=split,C=upper<=B,U=unresolved,-=empty;",
      "zlib/base85:",base64.b85encode(zlib.compress(tree,9)).decode())
```
