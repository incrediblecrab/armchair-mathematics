```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate
from math import comb, factorial, gcd

@cache
def S(n, k):
    if k < 0 or k > n:
        return 0
    if n == 0:
        return int(k == 0)
    return k*S(n-1, k) + S(n-1, k-1)

@cache
def L(n, h, k):
    # Distribute n labels among h named boxes and k nonempty unnamed boxes.
    if k < 0 or k > n:
        return 0
    if not n:
        return int(k == 0)
    return (h+k)*L(n-1, h, k) + L(n-1, h, k-1)

@cache
def universal_blocks(a, b, c):
    counts = Counter()
    for h in range(c+1):
        ways = S(c, h)
        if not ways:
            continue
        for ell in range(min(a, b)+1):
            # Pair the ell A-blocks with the ell B-blocks.
            v = ways * L(a,h,ell) * L(b,h,ell) * factorial(ell)
            if v:
                counts[h+ell] += v
    return tuple(counts.items())

def canonical(a, b, c):
    if a == 1:
        a, c = 0, c+1
    if b == 1:
        b, c = 0, c+1
    return min(a,b), max(a,b), c

def chromatic_linear(a, b, c):
    # P(t) = sum_j S(a,j) (t)_{c+j} (t-c-j)^b.
    value = 0
    for j in range(a+1):
        m = c+j
        if m:
            value += S(a,j)*(-1)**(m-1)*factorial(m-1)*(-m)**b
        elif b == 1:
            value += S(a,j)
    return value

@cache
def H(a, b, c):
    n = a+b+c
    if n == 1:
        return (1,)
    delta = [0]*(n+1)
    levels = Counter()
    for i in range(a+1):
        for j in range(b+1):
            choices = comb(a,i)*comb(b,j)
            for k, v in universal_blocks(a-i,b-j,c):
                d = n-i-j-k
                mult = v*choices
                levels[d] += mult
                if not d:
                    continue
                scale = mult if d % 2 else -mult
                sub = H(*canonical(i,j,k))
                for t, u in enumerate(sub):
                    delta[t] += scale*u
                    delta[t+d+1] -= scale*u
    assert levels[0] == levels[n-1] == 1
    assert levels[1] == a*b + (a+b)*c + comb(c,2)
    if a == b == 0:
        assert all(levels[n-k] == S(n,k) for k in range(1,n+1))
    out = list(accumulate(delta[:n]))
    out[-1] += (-1)**(n-1)
    assert out.pop() == 0
    assert out == out[::-1] and out[0] == abs(chromatic_linear(a,b,c))
    return tuple(out)

def gamma(f):
    p = len(f)-1
    rem = list(f)
    g = []
    for k in range(p//2+1):
        u = rem[k]
        g.append(u)
        for j in range(p-2*k+1):
            rem[k+j] -= u*comb(p-2*k,j)
    assert not any(rem)
    while g and not g[-1]:
        g.pop()
    return tuple(g)

def primitive(a):
    d = gcd(*a)
    return [v//d for v in a]

def negrem(a, b):
    # Positive scaling preserves the signs of the ordinary Sturm chain.
    a = a[:]
    lc = b[-1]
    while len(a) >= len(b):
        shift = len(a)-len(b)
        t = a[-1] if lc > 0 else -a[-1]
        a = [abs(lc)*v for v in a]
        for j, v in enumerate(b):
            a[shift+j] -= t*v
        while a and not a[-1]:
            a.pop()
        if a:
            a = primitive(a)
    return [-v for v in a]

def variations(vals):
    signs = [v > 0 for v in vals if v]
    return sum(s != t for s,t in zip(signs,signs[1:]))

@cache
def sturm(g):
    if len(g) == 1:
        return 0, 0, 0
    seq = [primitive(g), primitive([j*g[j] for j in range(1,len(g))])]
    while len(seq[-1]) > 1:
        rem = negrem(seq[-2], seq[-1])
        if not rem:
            import sympy as sp
            z = sp.Symbol("z")
            p = sp.Poly.from_list(list(reversed(g)),z,domain=sp.ZZ)
            sf = tuple(map(int,reversed(p.sqf_part().all_coeffs())))
            assert len(sf) < len(g)
            return sturm(sf)
        seq.append(rem)
    return (len(g)-1,
            variations(q[-1]*(-1)**(len(q)-1) for q in seq),
            variations(q[0] for q in seq))

def search():
    assert H(2,2,0) == (3,11,3)
    assert H(0,0,6) == (120,1440,3000,1440,120)
    by_n = defaultdict(list)
    hist = Counter()
    repeated = []
    all_g = set()
    for a in range(2,9):
        for b in range(a,19):
            for c in range(5):
                n = a+b+c
                key = a,b,c
                f = H(*key)
                g = gamma(f)
                degree, vm, vz = sturm(g)
                hist[len(g)-1,degree,vm,vz] += 1
                if degree != vm-vz:
                    print("DEFICIT", key, "H ascending", f, "gamma ascending", g,
                          "square-free degree, V(-inf), V(0)", (degree,vm,vz))
                    return
                if degree != len(g)-1:
                    repeated.append(key)
                all_g.add(g)
                by_n[n].append(g)
                if key in {(2,2,0),(2,6,0),(4,4,0),(2,2,4),(8,18,4)}:
                    print("example",key,"gamma ascending",g,flush=True)
    print("graphs", sum(hist.values()), "distinct gamma",len(all_g),
          "memoized H states",H.cache_info().currsize)
    print("(gamma degree, square-free degree, V(-inf), V(0)): multiplicity",
          sorted(hist.items()))
    print("repeated gamma roots",repeated)
    print("forced -1 multiplicities",
          sorted(Counter(n-2-2*(len(g)-1) for n,gs in by_n.items() for g in gs).items()),
          flush=True)

    # Look for strict rational cuts shared by all graphs of each vertex count.
    from fractions import Fraction
    grid = sorted({Fraction(j,16)*Fraction(2)**e for e in range(-48,13)
                   for j in range(16,32)})
    def sign_at(g, u, v):
        value, den = g[-1], 1
        for coeff in reversed(g[:-1]):
            den *= v
            value = coeff*den-u*value
        return (value > 0)-(value < 0)
    passed = []
    for n, gs in sorted(by_n.items()):
        gs = list(set(gs))
        m = len(gs[0])-1
        if not all(len(g)==m+1 and g[0]>0 and g[-1]>0 for g in gs):
            continue
        cuts = []
        for t in grid:
            if len(cuts) >= m-1:
                break
            target = (-1)**(len(cuts)+1)
            if all(sign_at(g,t.numerator,t.denominator)==target for g in gs):
                cuts.append(t)
        if len(cuts) == m-1:
            passed.append(n)
            if n in (8,12,20,30):
                print("N",n,"common interior cuts at z=-t, t =",
                      ", ".join(map(str,cuts)) or "(none)")
    print("N with full strict common separation on grid",passed)

search()
```
