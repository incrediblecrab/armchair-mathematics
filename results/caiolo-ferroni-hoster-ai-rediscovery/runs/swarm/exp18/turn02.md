```python
from itertools import product
from math import comb, prod
from collections import defaultdict
from functools import cache

# Count each chain as a product of binom(a,i) binom(b,j) binom(c,k).
# INF means the whole block was forced in by a saturated prefix.
INF = 99
types = sorted(
    [(i+j+k, (i,j,k)) for i in range(2) for j in range(4-i)
     for k in range(6-i-j) if i+j+k]
    + [(2+j+k, (INF,j,k)) for j in range(2) for k in range(4-j)]
    + [(4+k, (INF,INF,k)) for k in range(2)]
)

@cache
def flag_weight(mask):
    weights = [0]*3
    for s in range(16):
        if s & (s << 1):
            continue
        T = 31 ^ s
        if mask & ~T == 0:
            weights[s.bit_count()] += (-1)**(T.bit_count()-mask.bit_count())
    return weights

raw = defaultdict(lambda: [0]*3)
def visit(rank, u, lastfinite, mask, weight):
    for h,v in enumerate(flag_weight(mask)):
        raw[lastfinite][h] += weight*v
    for r,w in types:
        if r <= rank or any(x>y for x,y in zip(u,w)):
            continue
        mult = prod(comb(y,x) for x,y in zip(u,w) if y != INF)
        last = tuple(old if y == INF else y for old,y in zip(lastfinite,w))
        visit(r,w,last,mask | (1 << (r-1)),weight*mult)

z = (0,0,0)
visit(0,z,z,0,1)
raw = {J:v for J,v in raw.items() if any(v)}
print("raw multidegree:", tuple(max(J[i] for J in raw) for i in range(3)))

def gamma(a,b,c):
    return tuple(sum(v[h]*prod(comb(n,k) for n,k in zip((a,b,c),J))
                     for J,v in raw.items()) for h in range(3))

for abc in [(14,3,3),(4,13,3),(4,3,13),(6,7,8),(9,14,6)]:
    print("direct flag polynomial",abc,gamma(*abc))

# Vandermonde shift to binom(a-4,i) binom(b-3,j) binom(c-3,k).
def shifted(I):
    g = [0,0,0]
    for J,vec in raw.items():
        if all(j>=i for i,j in zip(I,J)):
            m = prod(comb(n,j-i) for n,i,j in zip((4,3,3),I,J))
            for h in range(3):
                g[h] += m*vec[h]
    return tuple(g)

coeff = {I:shifted(I) for I in product(range(2),range(4),range(6))}
# D - 504*p^2 = (q-26*p)^2 + 4*p*R, for G = p + q*t + r*t^2.
R = {I:13*q-r-295*p for I,(p,q,r) in coeff.items()}
print("R = 13q-r-295p, shifted coefficients by (i,j), ascending k:")
for i,j in product(range(2),range(4)):
    seq = [R[i,j,k] for k in range(6)]
    while seq and not seq[-1]:
        seq.pop()
    print((i,j),seq)
assert min(R.values()) >= 0 and R[z] > 0
assert all(p >= 0 and q >= 0 and r >= 0 for p,q,r in coeff.values())
print("R constant", R[z], "nonzero coefficients",sum(bool(v) for v in R.values()))
print("c-degree 5 gamma rows",[(J,v) for J,v in raw.items() if J[2]==5])

# Exact slice c=b=3, with A=a-4.
p,q,r = coeff[z]
P,Q,S = coeff[1,0,0]
print("b=c=3: D coefficients ascending in a-4:",
      (q*q-4*p*r,2*q*Q-4*(p*S+P*r),Q*Q-4*P*S))
```
