```python
from math import comb
from functools import cache
from hashlib import sha256
from itertools import groupby
import sympy as sp

# Saturated case: use falling factorials so the cutoff need not be integral.
t = sp.symbols("t", nonnegative=True)
def Lpoly(z, h):
    return sum(sp.prod(z-r for r in range(i))/sp.factorial(i) for i in range(h+1))

for a in range(1, 5):
    k = 5-a
    d = 1+t+2*a
    e = sp.Rational(k, a)*d
    gap = sp.Poly(2*(Lpoly(d-2,a-1)*Lpoly(e+1,k)
                     - Lpoly(d,a)*Lpoly(e-1,k-1)), t)
    den, num = gap.clear_denoms(convert=True)
    print("cutoff a,k =", (a,k), "P1-P0 numerator at p=1+t =", num.as_expr(),
          "denominator =", den, "nonnegative coefficients =", all(c >= 0 for c in num.all_coeffs()))

sat = []
for u in range(512):
    word = f"{u:09b}"
    H = max(2*word[:j].count("1")-j for j in range(10))
    for a in range(5):
        b = 4-a
        if 2*a <= H and 2*b <= 9-2*word.count("1")+H:
            sat.append((word,a,b))
print("saturated self-tests:", sat)

@cache
def ball(x,h):
    return sum(comb(x+2*h,i) for i in range(h+1))

def M(x,y,s):
    return (1 << (s%2))*max(ball(x,h)*ball(y,s//2-h) for h in range(s//2+1))

ij = [(h-j,j) for h in range(4) for j in range(h+1)]
budget = [512 if not (i+j) else M(1+2*i,1+2*j,9-2*(i+j)) for i,j in ij]
print("Newton budgets at (1,1):", budget)
assert budget == [512,260,260,92,72,92,20,16,16,20]

C = [tuple(comb(v,i) for i in range(4)) for v in range(767)]
def coarse(x,y):
    cx,cy = C[x-1],C[y-1]
    return sum(b*cx[i]*cy[j] for (i,j),b in zip(ij,budget))

survive = []
for p in range(1,767):
    for q in range(1,p+1):
        m = M(p,q,9)
        if coarse(p,q)>m:
            survive.append((p,q,m))

def digest(pairs):
    return sha256("".join(f"{p},{q}\n" for p,q in pairs).encode()).hexdigest()

print("first filter: tested", 766*767//2, "survivors", len(survive),
      "largest p,q", (max(p for p,q,m in survive),max(q for p,q,m in survive)),
      "sha256", digest((p,q) for p,q,m in survive))

# A minimal strict gain has S(x,y) <= M(x,y,9) at every proper lower
# anchor. Use no putative product bound at the target itself.
@cache
def anchor(x,y):
    return tuple(min(coarse(x,y),M(x,y,9)) if i+j==0
                 else M(x+2*i,y+2*j,9-2*(i+j)) for i,j in ij)

left = []
for p,q,m in survive:
    for x in range(1,p+1):
        for y in range(1,q+1):
            if (x,y)==(p,q):
                continue
            cx,cy = C[p-x],C[q-y]
            if sum(b*cx[i]*cy[j] for (i,j),b in zip(ij,anchor(x,y))) <= m:
                break
        else:
            continue
        break
    else:
        left.append((p,q))

print("proper-anchor survivors:",len(left),"sha256",digest(left))
for p,rows in groupby(left,lambda pq:pq[0]):
    print(p,":",",".join(str(q) for _,q in rows))
```
