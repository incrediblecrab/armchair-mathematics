```python
# A=1, m=5: the verifier (x+e)^4 uses x,e,+,square,square.
# Its Boolean sum has coefficients 1,4,6,4,2 in ascending order.
# Test all useful output DAGs of size <=7, over an algebraically closed
# field, with arbitrary scalar leaves (not just prime-field scalars).
from functools import lru_cache, reduce
from itertools import combinations_with_replacement
from math import gcd
from collections import defaultdict, Counter
from sympy import factorint

target = (1, 4, 6, 4, 2)
S = 7
# Pack exponent vectors in base 128. No tape tested has degree >=128.
@lru_cache(None)
def op(mul, a, b):
    d = defaultdict(int)
    if mul:
        for i, u in a:
            for j, v in b:
                d[i+j] += u*v
    else:
        for i, u in a+b:
            d[i] += u
    return tuple(sorted(d.items()))

def templates(k):
    leaves = [((1 << (7*i), 1),) for i in range(k+1)]  # x,c1,...,ck
    out = set()
    edges = []
    def label(j, vals):
        if j < 0:
            f = vals[-1]
            if {i & 127 for i,c in f}.issuperset(range(5)):
                out.add(f)
            return
        i,h = edges[j]
        a,b = vals[i],vals[h]
        for mul in (False,True):
            vals.append(op(mul,a,b))
            label(j-1,vals)
            vals.pop()
    def wire(t, need):
        if t <= k:
            if need == (1 << (k+1))-1:
                label(len(edges)-1,leaves.copy())
            return
        if not (need >> t) & 1:
            return
        for i,j in combinations_with_replacement(range(t),2):
            edges.append((i,j))
            wire(t-1,(need ^ (1<<t)) | (1<<i) | (1<<j))
            edges.pop()
    for n in range(2*k+1,S+1):
        wire(n-1,1<<(n-1))
    return out

# A primitive polynomial carries a set D of nonzero integers: it belongs
# to the input ideal after inverting D. Only division by content enlarges D.
def lm(f):
    return max(f,key=lambda e:(sum(e),e))

def prim(f,D):
    f = {e:c for e,c in f.items() if c}
    if not f:
        return f,D
    g = reduce(gcd,map(abs,f.values()))
    if g != 1:
        D = D | {g}
    if f[lm(f)] < 0:
        g = -g
    return {e:c//g for e,c in f.items()}, D

def cancel(F,G,U):
    f,D = F
    g,E = G
    a,b = lm(f),lm(g)
    h = gcd(f[a],g[b])
    m,n = g[b]//h, f[a]//h
    def shift(e,l):
        return tuple(i+j-t for i,j,t in zip(e,U,l))
    q = defaultdict(int)
    for e,c in f.items(): q[shift(e,a)] += m*c
    for e,c in g.items(): q[shift(e,b)] -= n*c
    return prim(q,D|E)

def certificate(k,t):
    zero = (0,)*k
    eq = defaultdict(dict)
    for e,c in t:
        a = tuple((e >> (7*i)) & 127 for i in range(1,k+1))
        eq[e & 127][a] = c
    for i,c in enumerate(target):
        eq[i][zero] = eq[i].get(zero,0)-c
    eq = [{e:c for e,c in f.items() if c} for f in eq.values()]
    const = [abs(f[zero]) for f in eq if set(f)=={zero}]
    if const:
        g = reduce(gcd,const)
        return {g} if g>1 else set()
    # Buchberger with integer cross-multiplication. Top reduction suffices:
    # whenever we adjoin a new row its leading monomial enlarges the LT ideal.
    todo = [prim(f,set()) for f in eq if f]
    todo.sort(key=lambda F:(max(map(sum,F[0])),len(F[0])),reverse=True)
    basis = []
    while todo:
        F = todo.pop()
        while F[0]:
            a = lm(F[0])
            G = next((G for b,G in basis if all(i<=j for i,j in zip(b,a))),None)
            if G is None:
                break
            F = cancel(F,G,a)
        if not F[0]:
            continue
        a = lm(F[0])
        if a == zero:
            return F[1]
        for b,G in basis:
            if any(min(i,j)>0 for i,j in zip(a,b)):
                todo.append(cancel(F,G,tuple(map(max,a,b))))
        basis.append((a,F))
    return None

# If the seven-gate computation existed, trim dead gates and merge x leaves.
# A connected binary DAG on <=7 nodes has <=4 leaves. With no scalar its
# constant term is 0, and with no x it is constant. The support screen can
# discard candidates only in characteristics 2,3, which are kept for patching.
bad = {2,3}
success = False
for k in (1,2,3):
    polys = templates(k)
    divisors = set()
    failures = 0
    for t in sorted(polys):
        D = certificate(k,t)
        if D is None:
            failures += 1
            if failures == 1:
                print("proper coefficient ideal at k =",k,"packed template:",t,flush=True)
        else:
            divisors.update(D)
    for d in divisors:
        bad.update(map(int,factorint(d)))
    success |= failures>0
    print("scalar leaves:",k,"distinct full-support templates:",len(polys),
          "proper ideals over Q:",failures,flush=True)
print("characteristic-zero seven-gate circuit exists:",success)
if not success:
    print("all primes still needing a patch (possibly overinclusive):", sorted(bad))
```
