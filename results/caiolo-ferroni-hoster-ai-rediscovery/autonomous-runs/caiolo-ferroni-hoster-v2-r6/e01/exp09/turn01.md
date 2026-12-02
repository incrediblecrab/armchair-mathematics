```python
from itertools import product
from math import prod, gcd
from collections import defaultdict

def branch(k, cap):
    return [(v, sum(v)) for v in product(range(3), repeat=k) if sum(v) < cap] + [((2,)*k, cap)]

states = sorted((i+j, a+b) for a,i in branch(2,3) for b,j in branch(3,5) if i+j < 7)
pred = [[] for _ in states]
for j,(r,q) in enumerate(states):
    for h,(s,p) in enumerate(states[:j]):
        if s < r and all(u <= v for u,v in zip(p,q)):
            entering = sum(1 << i for i in range(5) if p[i] == 0 and q[i] == 1)
            pred[j].append((h,entering))

def gamma(n):
    w = [prod(n[i] for i in range(5) if m >> i & 1) for m in range(32)]
    flags = [0]*64
    flags[0] = 1
    ends = [{0:1}]
    for j,(r,q) in enumerate(states[1:], 1):
        bit = 1 << (r-1)
        row = defaultdict(int)
        for h,m in pred[j]:
            for mask,ct in ends[h].items():
                row[mask | bit] += w[m]*ct
        ends.append(row)
        for mask,ct in row.items():
            flags[mask] += ct
    for i in range(6):
        for m in range(64):
            if m >> i & 1:
                flags[m] -= flags[m ^ (1 << i)]
    g = [0]*4
    for s in range(32):
        if not (s & (s << 1)):
            g[s.bit_count()] += flags[63 ^ s]
    return tuple(g)

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

# Forward differences: C[m] multiplies the squarefree monomial in n_i-3.
C = [gamma(tuple(3 + (m >> i & 1) for i in range(5))) for m in range(32)]
for i in range(5):
    for m in range(32):
        if m >> i & 1:
            C[m] = tuple(x-y for x,y in zip(C[m], C[m ^ (1<<i)]))
for i,j in product(range(3),range(4)):
    orbit = {C[m] for m in range(32) if (m&3).bit_count()==i and (m>>2).bit_count()==j}
    assert len(orbit)==1
    print("subset sizes", i,j, "gamma coefficients", orbit.pop())

def evaluate(n):
    weights = [prod(n[i]-3 for i in range(5) if m >> i & 1) for m in range(32)]
    return tuple(sum(w*c[j] for w,c in zip(weights,C)) for j in range(4))

for n in [(3,)*5, (3,5,7,11,13)]:
    g = evaluate(n)
    assert g == gamma(n)
    print("sample", n, g, "discriminant", disc(g))

# Compute every coefficient of the discriminant over the entire shifted orthant.
# Base-5 exponent packing is injective since each individual degree is <=4.
def mul(p,q):
    z = defaultdict(int)
    for k,v in p.items():
        for l,w in q.items():
            z[k+l] += v*w
    return z

keys = [sum(5**i for i in range(5) if m >> i & 1) for m in range(32)]
a,b,c,d = [{k:row[j] for k,row in zip(keys,C)} for j in range(4)]
bc,ad,ac,cc,bd,bb = (mul(p,q) for p,q in [(b,c),(a,d),(a,c),(c,c),(b,d),(b,b)])
D = defaultdict(int)
for factor,p,q in [(1,bc,bc),(-4,ac,cc),(-4,bb,bd),(-27,ad,ad),(18,ad,bc)]:
    for k,v in mul(p,q).items():
        D[k] += factor*v
values = [D[k] for k in range(5**5)]
print("discriminant coefficients: positive, zero, negative, min, max, constant",
      sum(v>0 for v in values), values.count(0), sum(v<0 for v in values),
      min(values), max(values), values[0])
assert D[0] == disc(C[0])

# Try a shorter whole-family certificate: rational test points where all
# coefficient cubics have the same strict sign.
sign_points = {}
for size in range(2,151):
    for p in range(1,size):
        q = size-p
        if gcd(p,q) != 1:
            continue
        vals = [a*q**3-b*p*q*q+c*p*p*q-d*p**3 for a,b,c,d in C]
        sign = 1 if min(vals)>0 else -1 if max(vals)<0 else 0
        if sign and sign not in sign_points:
            sign_points[sign] = (p,q,min(vals),max(vals))
for p,q in [(1,1),(1,2),(1,4),(1,8),(1,10),(1,16),(2,1),(4,1),(8,1)]:
    vals = [a*q**3-b*p*q*q+c*p*p*q-d*p**3 for a,b,c,d in C]
    print("at -%d/%d, scaled coefficient range" % (p,q), min(vals),max(vals))
print("simplest strict sign points (-p/q):", sign_points)
```
