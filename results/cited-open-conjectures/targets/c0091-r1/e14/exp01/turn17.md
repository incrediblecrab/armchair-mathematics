```python
from collections import Counter
from functools import cache
from math import comb, factorial, gcd, prod
from itertools import product

# Independent Burnside census: no recursive graph generator or table code.
# Each mark is characterized by its degree 2; all unmarked vertices have degree 3.
@cache
def partitions(n, top):
    if n == 0:
        return ((),)
    return tuple((a,) + p for a in range(min(n, top), 0, -1)
                 for p in partitions(n-a, a))

def class_size(p):
    z = prod(a**m * factorial(m) for a, m in Counter(p).items())
    return factorial(sum(p)) // z

@cache
def fixed(cycles):
    # Number of simple graph edge sets fixed by this permutation and meeting
    # these residual degrees. Cycles of the same type remain distinguishable.
    if not cycles:
        return 1
    if sum(a*d for a,d in cycles) % 2:
        return 0
    (a,d), *rest = cycles
    rest = list(rest)
    def cross(i, need):
        if not need:
            return fixed(tuple(sorted((s for s in rest if s[1]), reverse=True)))
        if i == len(rest):
            return 0
        b,e = rest[i]
        g = gcd(a,b)
        # Each of the g cross-edge orbits gives b/g neighbours on the
        # first cycle and a/g on the second.
        u,v = b//g, a//g
        value = 0
        for t in range(1+min(g,need//u,e//v)):
            rest[i] = (b,e-t*v)
            value += comb(g,t)*cross(i+1,need-t*u)
        rest[i] = (b,e)
        return value
    value = 0
    # Within one permutation cycle, each ordinary offset contributes
    # degree 2; the antipodal matching contributes degree 1.
    offsets = (a-1)//2
    for antipode in range(1+int(a%2==0)):
        for t in range(1+min(offsets,(d-antipode)//2)):
            value += comb(offsets,t)*cross(0,d-antipode-2*t)
    return value

def burnside(k,j):
    total = 0
    for p in partitions(k,k):
        for q in partitions(j,j):
            cs = tuple(sorted([(a,3) for a in p]+[(a,2) for a in q],reverse=True))
            total += class_size(p)*class_size(q)*fixed(cs)
    denom = factorial(k)*factorial(j)
    assert total%denom==0
    return total//denom

K,J = 12,5
keys = sorted(product(range(0,K+1,2),range(J+1)),key=lambda t:(sum(t),t))
all_graphs = {(k,j):burnside(k,j) for k,j in keys}

def add_component_types(series,k,j,c):
    if not c:
        return series
    result = Counter(series)
    for (u,v),old in series.items():
        t = 1
        while u+t*k <= K and v+t*j <= J:
            result[u+t*k,v+t*j] += old*comb(c+t-1,t)
            t += 1
    return result

# Factor the unlabelled generating series into multisets of connected
# components. Keeping only factors with j>0 forbids portless components.
parts = Counter({(0,0):1})
portful = Counter(parts)
connected = {}
for k,j in keys:
    if k==j==0:
        continue
    c = connected[k,j] = all_graphs[k,j]-parts[k,j]
    assert c>=0
    parts = add_component_types(parts,k,j,c)
    if j:
        portful = add_component_types(portful,k,j,c)
assert all(parts[t]==all_graphs[t] for t in keys)

expected = [(1,0),(6,1),(52,7),(536,45),(6374,316),(86577,2487),(1318496,22620)]
for idx,k in enumerate(range(0,K+1,2)):
    c,f = connected[k,5],portful[k,5]
    print("order",k+5,"connected",c,"disconnected with no portless component",f-c,
          "all (allow portless components)",all_graphs[k,5],flush=True)
    assert (c,f-c)==expected[idx]
print("Burnside fixed-count states",fixed.cache_info().currsize)

# Cross-check the geometric obstruction directly with a canonical palette.
# u0,u1,u2 form a triangle; their opposite ends x,y,z occur in order
# on the square x-y-z-w-x. The fourth vertex w need not be constrained.
counts = [0,0,0]
for x,y,z in product(range(3),repeat=3):
    if x==0 or y==1 or z==2 or x==y or y==z:
        continue
    counts[0]+=1
    if len({1,x,z})!=2:
        continue
    counts[1]+=1
    for w in range(4):  # 3 represents any colour not used on the triangle
        if w not in (x,z) and len({0,y,w})==len({2,y,w})==2:
            counts[2]+=1
assert counts==[4,2,0]
print("triangle-square branch counts",counts)

small = sum(portful[k,5] for k in range(0,12,2))-1-101
big = portful[12,5]-985
assert (small,big)==(96300,1340131)
for order,total,con,blocked in [
    ("17 x non-S <=15",120*small*big,15485996168880,396574716),
    ("17 x 17",120*big*big,215509714821060,3135849960)]:
    print(order,"all ordered joins",total,"disconnected",total-con,
          "connected impossible",blocked,"connected four-colourable",con-blocked)
```
