```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, gcd
import sympy as sp

x = sp.Symbol("x")

@cache
def kernel(r, s, t):
    if (r, s, t) == (0, 0, 0):
        return {(0, 0, 0): 1}
    if r:
        prev, shifts = kernel(r-1, s, t), ((1,0,0), (1,1,0))
    elif s:
        prev, shifts = kernel(0, s-1, t), ((0,1,0), (0,1,1))
    else:
        prev, shifts = kernel(0, 0, t-1), ((0,0,1), (1,0,1))
    out = Counter(prev)
    for (i,j,k), v in prev.items():
        for a,b,c in shifts:
            out[i+a,j+b,k+c] += v
    return dict(out)

def trim(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return tuple(a)

def times_h(a, n):
    for _ in range(n):
        a = tuple(u+v for u,v in zip((*a,0), (0,*a)))
    return trim(a)

def stable_numerator(r,s,t,j,k):
    # [z^k](1+z)^t e_j(x^[r],(1+x+z)^[s]), ascending x coefficients.
    out = [0]*(j+1)
    for a in range(max(0,j-s), min(r,j)+1):
        b = j-a
        for ell in range(max(0,k-t), min(b,k)+1):
            v = comb(r,a)*comb(s,b)*comb(t,k-ell)*comb(b,ell)
            for u in range(b-ell+1):
                out[a+u] += v*comb(b-ell,u)
    return trim(out)

def primitive_core(row):
    # Strip the roots 0 and -1 exactly before applying Sturm's theorem.
    f = row
    while f[0] == 0:
        f = f[1:]
    while len(f)>1 and sum(f[::2]) == sum(f[1::2]):
        q = [f[0]]
        for a in f[1:-1]:
            q.append(a-q[-1])
        assert q[-1] == f[-1]
        f = tuple(q)
    g = gcd(*f)
    return tuple(a//g for a in f)

@cache
def sturm_negative(core):
    if len(core) == 1:
        return True
    p = sp.Poly.from_list(list(reversed(core)), gens=x, domain=sp.QQ).sqf_part()
    return p.count_roots(-sp.oo, 0) == p.degree()

counts = Counter()
example = None
for r,s,t in product(range(6), repeat=3):
    K = kernel(r,s,t)
    for j,k in product(range(r+s+1), range(s+t+1)):
        row = trim(K.get((i,j,k),0) for i in range(r+t+1))
        H = stable_numerator(r,s,t,j,k)
        D = r-j+k
        assert times_h(row,max(-D,0)) == times_h(H,max(D,0)), (r,s,t,j,k)
        counts["extraction identities"] += 1
        if not row:
            continue
        counts["nonzero rows"] += 1
        counts["nonzero rows requiring exact division"] += int(D<0)
        core = primitive_core(row)
        assert sturm_negative(core), (r,s,t,j,k,core)
        if D<0 and (example is None or len(core)>len(example[-1])):
            example = (r,s,t,j,k,D,row,core)

print("r,s,t independently 0..5:", dict(counts))
print("distinct primitive cores checked:", sturm_negative.cache_info().currsize)
print("negative-prefactor example (r,s,t,j,k,D,row,primitive core), ascending coefficients:", example)
```
