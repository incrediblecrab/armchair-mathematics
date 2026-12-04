```python
# Patch the odd exceptional primes at m=6, s=8. With t=x+e, the
# verifier has x,e,t,t^2,t^4 and one remaining gate. Test several
# choices for that last gate against arbitrary algebraic-closure scalars.
from functools import lru_cache
from itertools import combinations_with_replacement
from collections import defaultdict, Counter
from math import comb
from sympy import Poly, groebner, symbols

P = (3, 7)
cs = symbols("c0:3")
S = 8

def shift_sum(d):
    return [comb(d,j) + int(j == d) for j in range(d+1)]

targets = {}
for p in P:
    variants = {"t^5": shift_sum(5), "t^6": shift_sum(6)}
    for label, summand in [("t",shift_sum(1)), ("t^2",shift_sum(2)),
                            ("e",[1]), ("x",[0,2])]:
        z = shift_sum(4)
        for j,c in enumerate(summand):
            z[j] += c
        variants["t^4+"+label] = z
    for name,z in variants.items():
        targets[p,name] = {i:c%p for i,c in enumerate(z) if c%p}
assert all(0 in t and max(t)>0 for t in targets.values())

@lru_cache(maxsize=65536)
def op(a,b,mul):
    f = defaultdict(int)
    if mul:
        for i,c in a:
            for j,d in b:
                f[i+j] += c*d
    else:
        for i,c in a+b:
            f[i] += c
    return tuple(sorted(f.items()))

def templates(k):
    leaves = [((128**i,1),) for i in range(k+1)]
    edges, seen = [], set()
    def label(j,vals):
        if j<0:
            t = vals[-1]
            sup = {e%128 for e,c in t}
            if 0 in sup and any(z.keys() <= sup for z in targets.values()):
                seen.add(t)
            return
        i,h = edges[j]
        a,b = vals[i],vals[h]
        for mul in (False,True):
            vals.append(op(a,b,mul))
            label(j-1,vals)
            vals.pop()
    def wire(n,need):
        if n <= k:
            if need == (1<<(k+1))-1:
                label(len(edges)-1,leaves.copy())
            return
        if not (need >> n)&1:
            return
        for i,h in combinations_with_replacement(range(n),2):
            edges.append((i,h))
            wire(n-1,(need^(1<<n)) | (1<<i) | (1<<h))
            edges.pop()
    for size in range(2*k+1,S+1):
        wire(size-1,1<<(size-1))
    return seen

def admits(t,k,z,p):
    zero = (0,)*k
    eq = defaultdict(dict)
    for e,c in t:
        if c%p:
            a = tuple((e//128**j)%128 for j in range(1,k+1))
            eq[e%128][a] = c%p
    if not z.keys() <= eq.keys():
        return False
    for j,c in z.items():
        a = (eq[j].get(zero,0)-c)%p
        if a:
            eq[j][zero] = a
        else:
            eq[j].pop(zero,None)
    if any(len(row)==1 and zero in row for row in eq.values()):
        return False
    rows = [Poly.from_dict(row,cs[:k],modulus=p) for row in eq.values() if row]
    if not rows:
        return True
    if k==1:
        rows.sort(key=lambda f:f.degree())
        g = rows[0]
        for f in rows[1:]:
            g = g.gcd(f)
            if g.degree()==0:
                return False
        return g.degree()>0
    gb = groebner([f.as_expr() for f in rows],*cs[:k],modulus=p,order="grevlex")
    return not any(f.is_one for f in gb.polys)

witness = {}
# Zero scalars cannot give a nonzero constant term. More than three
# scalar leaves in addition to x cannot be connected using eight gates.
for k in (1,2,3):
    polys = templates(k)
    print("scalar leaves",k,"distinct templates after support screen",len(polys),flush=True)
    for t in polys:
        for key,z in targets.items():
            if key not in witness and admits(t,k,z,key[0]):
                witness[key] = (k,t)
    op.cache_clear()

for p in P:
    print("characteristic",p)
    for key,z in targets.items():
        if key[0]==p:
            print(" ", key[1], "coefficients",sorted(z.items()),
                  "size <= 8" if key in witness else "PROVED size > 8")
```
