```python
# Determine which candidate primes really admit a seven-gate circuit over
# the algebraic closure, not just over the prime field.  No numerical probes.
from functools import lru_cache
from itertools import combinations_with_replacement
from collections import defaultdict
from sympy import Poly, groebner, symbols

primes = [3,5,7,13,17,19,23,31,59,73,79,127,151,191]
T = (1,4,6,4,2)
witness = {2: "constant 1"}
cs = symbols("a:3")

@lru_cache(None)
def combine(a,b,times):
    f = defaultdict(int)
    if times:
        for i,u in a:
            for j,v in b:
                f[i+j] += u*v
    else:
        for i,u in a+b:
            f[i] += u
    return tuple(sorted(f.items()))

def templates(k):
    leaves = [((128**i,1),) for i in range(k+1)]
    found = set()
    edges = []
    def label(j,vals):
        if j < 0:
            t = vals[-1]
            # Every tested odd characteristic needs x^0,x^1,x^3,x^4.
            if {0,1,3,4} <= {e%128 for e,c in t}:
                found.add(t)
            return
        i,h = edges[j]
        for times in (False,True):
            vals.append(combine(vals[i],vals[h],times))
            label(j-1,vals)
            vals.pop()
    def descend(n,need):
        if n <= k:
            if need == 2**(k+1)-1:
                label(len(edges)-1,leaves.copy())
            return
        if not (need >> n)&1:
            return
        for i,j in combinations_with_replacement(range(n),2):
            edges.append((i,j))
            descend(n-1,(need ^ (1<<n)) | (1<<i) | (1<<j))
            edges.pop()
    for size in range(2*k+1,8):
        descend(size-1,1<<(size-1))
    return sorted(found)

def coefficient_equations(k,t):
    eq = defaultdict(dict)
    zero = (0,)*k
    for e,c in t:
        eq[e%128][tuple((e//128**j)%128 for j in range(1,k+1))] = c
    for i,c in enumerate(T):
        eq[i][zero] = eq[i].get(zero,0)-c
    return list(eq.values())

def proper(k,eq,p):
    rows = []
    for row in eq:
        f = {a:c%p for a,c in row.items() if c%p}
        if not f:
            continue
        if set(f)=={(0,)*k}:
            return False
        rows.append(Poly.from_dict(f,cs[:k],modulus=p))
    if not rows:
        return True
    if k==1:
        g = rows[0]
        for h in rows[1:]:
            g = g.gcd(h)
            if g.degree()==0:
                return False
        return True
    basis = groebner([f.as_expr() for f in rows],*cs[:k],modulus=p,order="grevlex")
    return not any(f.is_one for f in basis.polys)

for k in (1,2,3):
    polys = templates(k)
    print("scalar leaves",k,"templates after common support filter",len(polys),flush=True)
    for t in polys:
        eq = coefficient_equations(k,t)
        for p in primes:
            if p not in witness and proper(k,eq,p):
                witness[p] = (k,t)
                print("proper ideal:",p,"scalar leaves:",k,"packed template:",t,flush=True)

print("actual exceptional characteristics for this specimen:",sorted(witness))
print("budget 5 patches unnecessary at:",[p for p in primes if p not in witness])
```
