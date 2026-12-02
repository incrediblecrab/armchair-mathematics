```python
from math import comb, factorial
from importlib.util import find_spec
from ctypes.util import find_library
from shutil import which

# Gessel/Toda, with coefficients scaled by (s!)^2.
# The hook test needs s <= 260 and k <= 195, with s+k <= 455.
T, K = 455, 195
fac = [factorial(s) for s in range(T+1)]
bin2, dif2 = [], []
for s in range(T+1):
    row = [comb(s,i) for i in range(s+1)]
    bin2.append([x*x for x in row])
    dif2.append([(row[i]-(row[i-1] if i else 0))**2
                 for i in range(s//2+1)])
M = [[1]+[0]*T, [1]*T]
for k in range(2,K+1):
    old, cur = M[-2:]
    nxt = fac[:k+1]
    for s in range(k+1,T-k+1):
        up = sum(w*cur[i]*cur[s+1-i] for i,w in enumerate(dif2[s]))
        down = sum(bin2[s][i]*old[i]*nxt[s-i] for i in range(1,s+1))
        nxt.append(up-down)
    M.append(nxt)

def p(s,k):
    if k < 1 or k > s:
        return 0
    return M[k][s]-M[k-1][s]

assert [p(8,k) for k in range(1,9)] == [1,1429,14337,17557,6105,841,49,1]

def gap(b,s):
    k = s-b
    return p(s+1,k)-p(s,k-1)-(2*k-1)*p(s,k)

def counters():
    return dict(negative=0, zero=0, positive=0, least_positive=None,
                first_negative=None)

def record(stats,v,where):
    label = "negative" if v < 0 else "positive" if v else "zero"
    stats[label] += 1
    if v < 0 and stats["first_negative"] is None:
        stats["first_negative"] = (where,v)
    if v > 0 and (stats["least_positive"] is None or v < stats["least_positive"][1]):
        stats["least_positive"] = (where,v)

direct, newton = counters(), counters()
for b in range(65):
    base = 2*b+2
    for s in range(b+1,base):
        record(direct,gap(b,s),(b,s))
    a = [gap(b,base+t) for t in range(2*b+2)]
    for order in range(2*b+2):
        record(newton,a[0],(b,order))
        a = [y-x for x,y in zip(a,a[1:])]
print("hook b=0..64; direct",direct,"Newton",newton,flush=True)

bases, prefix = [], counters()
for k in range(2,33):
    a,c = 2*k-1,(k-1)**2
    U,V = M[k],M[k-1]
    N = next((s for s in range(k,len(U)-1)
              if U[s+1] > max(a,c)*U[s] and
              U[s+1]-a*U[s] >= max(0,c-a+1)*V[s]),None)
    bases.append(N)
    for s in range(k,N if N is not None else len(U)-1):
        record(prefix,p(s+1,k)-p(s,k-1)-a*p(s,k),(k,s))
print("first width bases k=2..32",bases,"direct",prefix)
print("arithmetic backends",[(m,find_spec(m) is not None) for m in ("flint","gmpy2")],
      "libraries",[(l,find_library(l)) for l in ("gmp","flint")],
      "compiler",which("g++"))
```
