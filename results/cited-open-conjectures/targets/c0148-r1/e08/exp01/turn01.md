```python
from fractions import Fraction as Q
from functools import cache
from itertools import accumulate, product
from math import factorial, prod

def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for tail in partitions(n-a, a):
            yield (a,) + tail

def dominates(a, b):
    # All callers compare partitions of the same size.
    return len(a) <= len(b) and all(x >= y for x, y in zip(accumulate(a), accumulate(b)))

@cache
def strips(nu):
    # Macdonald horizontal-strip branching: psi_{nu/eta} is the product
    # of b_eta/b_nu over old cells in changed rows but unchanged columns.
    out = {}
    for e in product(*(range(lo, hi+1) for lo, hi in zip(nu[1:]+(0,), nu))):
        size = sum(nu)-sum(e)
        if not size:
            continue
        cols = {j for i in range(len(nu)) for j in range(e[i], nu[i])}
        factors = []
        for i, hi in enumerate(nu):
            if hi == e[i]:
                continue
            for j in range(e[i]):
                if j not in cols:
                    leg = sum(h > j for h in nu[i+1:])
                    factors.append((e[i]-j-1, hi-j-1, leg))
        eta = tuple(x for x in e if x)
        out.setdefault(size, []).append((eta, tuple(factors)))
    return out

@cache
def branches(nu, content):
    return [(e, f) for e, f in strips(nu).get(content[0], ())
            if dominates(e, content[1:])]

@cache
def kostka(nu, content):
    if not content:
        return int(not nu)
    return sum(kostka(e, content[1:]) for e, _ in branches(nu, content))

def lagrange(start, deg, x, d=1):
    # Weights for d^deg * f(x/d) on consecutive integer nodes.
    return [Q(prod(x-d*(start+j) for j in range(deg+1) if j != i),
              (-1)**(deg-i)*factorial(i)*factorial(deg-i))
            for i in range(deg+1)]

def integral(x):
    assert x.denominator == 1, x
    return x.numerator

def run(r):
    mu = (4,)*r + (1,)*3
    n = sum(mu)
    cells = [(h-j-1, sum(v > j for v in mu[i+1:]))
             for i, h in enumerate(mu) for j in range(h)]
    B = sum(l+1 for a,l in cells)
    L = [p for p in partitions(n,4) if dominates(mu,p)]
    assert L[0] == mu and L[-1] == (1,)*n
    lower = [[(i, kostka(v,p)) for i,v in enumerate(L[:j]) if dominates(v,p)]
             for j,p in enumerate(L)]

    def sample(mode, u, active):
        @cache
        def b(a,l):
            if mode == 'Jack':  # t=q^u as q -> 1, so m=-u
                return Q(a+u*(l+1), a+1+u*l)
            return Q(1-2**a*u**(l+1), 1-2**(a+1)*u**l)

        @cache
        def psi(f):
            return prod(b(a,l)/b(A,l) for a,A,l in f)

        @cache
        def mono(v,p):
            if not p:
                return int(not v)
            return sum(psi(f)*mono(e,p[1:]) for e,f in branches(v,p))

        norm = (prod(-a-u*(l+1) for a,l in cells) if mode == 'Jack'
                else prod(1-2**a*u**(l+1) for a,l in cells))
        schur = {}
        for j in active:
            schur[j] = integral(norm*mono(mu,L[j])) - sum(
                k*schur[i] for i,k in lower[j])
        if (mode,u) in [('Jack',1), ('Mac',2)]:
            assert all(v == (norm if j == 0 else 0) for j,v in schur.items())
        mono.cache_clear()
        psi.cache_clear()
        b.cache_clear()
        return schur

    samples = [sample('Jack', u, range(len(L))) for u in range(1,n+2)]
    zero = {}
    print("mu =",mu,"n =",n,"B =",B,"strict targets =",len(L)-1,flush=True)
    for m in (1,2):
        weights = lagrange(1,n,-m)
        c = [integral(sum(w*s[j] for w,s in zip(weights,samples))) for j in range(len(L))]
        assert c[-1] == prod(m*(i+1)+j for i,h in enumerate(mu) for j in range(h))
        zero[m] = [j for j in range(1,len(L)) if c[j] == 0]
        neg = [(L[j],c[j]) for j in range(1,len(L)) if c[j] < 0]
        pos = [j for j in range(1,len(L)) if c[j] > 0]
        print("m =",m,"Jack zeros =",len(zero[m]),"positives =",len(pos),
              "negatives =",neg,"first lex-descending positive =", (L[pos[0]],c[pos[0]]) if pos else None,
              "first zero =",L[zero[m][0]] if zero[m] else None,flush=True)

    wanted = sorted(set(zero[1]+zero[2]))
    if not wanted:
        return
    active = [i for i,p in enumerate(L) if any(dominates(p,L[j]) for j in wanted)]
    # Interpolate integral J(2,t), never monic P at a resonant t.
    samples2 = [sample('Mac',t,active) for t in range(2,B+3)]
    for m in (1,2):
        weights = lagrange(2,B,1,2**m)
        c2 = {j:integral(sum(w*s[j] for w,s in zip(weights,samples2))) for j in zero[m]}
        live = [(L[j],v) for j,v in c2.items() if v]
        print("m =",m,"zero at both =",len(c2)-len(live),"zero at 1 but not 2 =",live,flush=True)
        if live:
            j = L.index(live[0][0])
            print("J(2,t) Schur samples at t=2,...,B+2:",[s[j] for s in samples2],flush=True)

for r in (3,4):
    run(r)
```
