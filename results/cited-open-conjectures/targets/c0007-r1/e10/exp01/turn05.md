```python
from itertools import combinations, product
from collections import Counter
from math import comb, prod

n = 18
V = tuple(range(n))
E = tuple(combinations(V, 2))
mask = int("835a69bfbeb7f7cef95befa36ff036fb1f1b0", 16)
assert mask.bit_length() <= len(E)
R = [[False]*n for _ in V]
for i, (a,b) in enumerate(E):
    R[a][b] = R[b][a] = bool((mask >> i) & 1)

four = tuple(combinations(V, 4))
six = tuple(combinations(V, 6))
def blue_ap(a,b,c,d,e,f):
    return not (R[a][f] or R[b][f] or R[b][e] or R[c][e] or R[c][d])
nr = sum(all(R[i][j] for i,j in combinations(q,2)) for q in four)
nb = sum(blue_ap(*q) for q in six)
print("direct certificate: red K4", nr, "/", len(four), "blue AP6", nb, "/", len(six))
assert (nr,len(four),nb,len(six)) == (0,3060,0,18564)
blue_deg = [n-1-sum(row) for row in R]
print("blue edges", sum(blue_deg)//2, "blue degree histogram", sorted(Counter(blue_deg).items()))

x,y = 5,14
def rn(v):
    return {i for i in V if R[v][i]}
def local_mask(order):
    return sum(int(R[i][j]) << k for k,(i,j) in enumerate(combinations(order,2)))
X,Y = rn(x)|{x},rn(y)|{y}
C = sorted(rn(x)&rn(y))
P = sorted(set(V)-(X|Y))
U,W = sorted(X-Y),sorted(Y-X)
assert R[x][y] and blue_deg[x] == min(blue_deg) and blue_deg[y] <= 7
assert all(not R[i][j] for i,j in combinations(C,2)) and not P
print("0-based anchors (x,y,d,e,p,c)", (x,y,blue_deg[x],blue_deg[y],len(P),len(C)))
for a in (x,y):
    local = sorted(rn(a))
    print("open red neighbourhood of",a,local,"lex red mask",hex(local_mask(local)),
          "red triangles",sum(all(R[i][j] for i,j in combinations(q,2)) for q in combinations(local,3)),
          "blue AP6",sum(blue_ap(*q) for q in combinations(local,6)))
print("common red",C,"private sets X-only,Y-only",U,W)
cross = list(product(U,W))
mc = sum(int(R[i][j]) << k for k,(i,j) in enumerate(cross))
print("residual crossing edges",len(cross),"red",mc.bit_count(),"row-major red mask",hex(mc))

# Exhaust all compatible orders for this particular completion, preserving
# both closed-neighbourhood orders, without counting reversals as equivalent.
def shuffles(a,b):
    if not a or not b:
        yield tuple(a+b)
        return
    for s in shuffles(a[1:],b):
        yield (a[0],)+s
    for s in shuffles(a,b[1:]):
        yield (b[0],)+s
shared = sorted(X&Y)
cuts = [-1,*shared,n]
options = []
for low,high in zip(cuts,cuts[1:]):
    a=[i for i in U if low<i<high]
    b=[i for i in W if low<i<high]
    opts=list(shuffles(a,b))
    assert len(opts)==comb(len(a)+len(b),len(a))
    options.append([s+((high,) if high<n else ()) for s in opts])
tested = good = 0
for gaps in product(*options):
    order = sum(gaps,())
    assert sorted(order)==list(V)
    assert [i for i in order if i in X]==sorted(X) and [i for i in order if i in Y]==sorted(Y)
    tested += 1
    good += not any(blue_ap(*q) for q in combinations(order,6))
assert tested == prod(map(len,options)) and good
print("fixed completion: compatible interleavings",tested,"avoiding interleavings",good)
print("F(4,6) =", (3*4*6-5*4+1)//2-2*6+5)
```
