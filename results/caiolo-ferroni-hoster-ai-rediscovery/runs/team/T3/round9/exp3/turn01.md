```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb

def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out

@cache
def power(a, b, n):
    return [comb(n,j)*a**(n-j)*b**j for j in range(n+1)]

@cache
def line_weights(k, z, b, c):
    # z occupied before the line, b more at its first flat, c more by its last.
    any_first = mul(power(3,3,z), power(3,2,b))
    no_pair = power(3,1,z+b)
    first = [x-y for x,y in zip(any_first, no_pair)]
    return mul(mul(first, power(3,2,c)), power(1,1,k-z-b-c))

def flag_basis(k):
    r = k+2
    table = [[0]*(1 << (r-1)) for _ in range(k+1)]
    for mask in range(1 << (r-1)):
        ranks = [0] + [i for i in range(1,r) if mask & (1 << (i-1))] + [r]
        for i in range(len(ranks)-1):  # last flat with zero intersection
            for j in range(i+1, len(ranks)):  # first flat containing W
                n = [s - (0 if t <= i else 1 if t < j else 2)
                     for t,s in enumerate(ranks)]
                if n[j] < 1 or any(a>b for a,b in zip(n,n[1:])):
                    continue
                ways = 1
                for a,b in zip(n,n[1:]):
                    ways *= comb(k-a,b-a)
                z = n[i]
                if j == i+1:
                    table[0][mask] += ways*3**z
                    continue
                w = line_weights(k,z,n[i+1]-z,n[j-1]-n[i+1])
                for h in range(1,k+1):
                    v, rem = divmod(ways*w[h], comb(k,h))
                    assert rem == 0
                    table[h][mask] += v
    return table

def gamma(f, d):
    beta = f.copy()
    for i in range(d):
        bit = 1 << i
        for s in range(1 << d):
            if s & bit:
                beta[s] -= beta[s ^ bit]
    g = [0]*(1+d//2)
    for s in range(1 << (d-1)):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[((1 << d)-1) ^ s]
    return tuple(g)

def direct_flags(rows):
    k = len(rows)
    full = (1 << (3*k))-1
    rk = [0]*(full+1)
    for a in range(full+1):
        occupied, dirs = 0, 0
        for i,(p,q,s) in enumerate(rows):
            m = (a >> (3*i)) & 7
            occupied += bool(m)
            if m == 3:
                dirs |= 1 << p
            elif m == 5:
                dirs |= 1 << q
            elif m == 6:
                dirs |= 1 << s
            elif m == 7:
                dirs |= (1 << p) | (1 << q)
        rk[a] = occupied + min(2,dirs.bit_count())
    dp = {0:{0:1}}
    for a in range(1, full+1):
        missing = full ^ a
        while missing:
            bit = missing & -missing
            if rk[a | bit] == rk[a]:
                break
            missing ^= bit
        if missing:
            continue
        tag = 0 if a == full else 1 << (rk[a]-1)
        v = Counter()
        b = a
        while b:
            b = (b-1) & a
            if b in dp:
                for s,t in dp[b].items():
                    v[s | tag] += t
        dp[a] = v
    return [dp[full][s] for s in range(1 << (rk[full]-1))], len(dp)

def parts(n, cap):
    if not n:
        yield ()
    for h in range(min(n,cap),0,-1):
        for p in parts(n-h,h):
            yield (h,)+p

def assemble(basis,p):
    return tuple(a+sum(basis[h][i] for h in p) for i,a in enumerate(basis[0]))

def disc(g):
    if len(g)==4:
        d,c,b,a = g
        return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
    e,d,c,b,a = g
    I = 12*a*e-3*b*d+c*c
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    D, rem = divmod(4*I**3-J**2,27)
    assert not rem
    return D

def separators(gs):
    m = len(gs[0])-1
    for limit in (4,8,16,32,64,128):
        xs = sorted({Fraction(a,b) for a in range(1,limit+1)
                                   for b in range(1,limit+1)})
        cert = []
        for x in xs:
            a,b = x.numerator,x.denominator
            weights = [(-a)**i*b**(m-i) for i in range(m+1)]
            sign = (-1)**(1+len(cert))
            margin = None
            for g in gs:
                v = sign*sum(c*w for c,w in zip(g,weights))
                if v <= 0:
                    break
                margin = v if margin is None else min(margin,v)
            else:
                cert.append((str(-x),margin))
                if len(cert)==m-1:
                    return cert
    return None

for k in range(5,9):
    d = k+1
    f = flag_basis(k)
    if k==5:
        rows = [(0,1,2),(0,1,3),(0,2,4),(1,3,4),(0,3,5)]
        p = tuple(Counter(s for row in rows for s in row).values())
        actual, nf = direct_flags(rows)
        assert tuple(actual) == assemble(f,p)
        print("independent subset-rank flag check:",nf,"flats,",len(actual),"rank sets",flush=True)
    basis = [gamma(v,d) for v in f]
    pol = {p:assemble(basis,p) for p in parts(3*k,k)}
    gs = list(dict.fromkeys(pol.values()))
    assert all(min(g)>0 for g in gs)
    cert = separators(gs)
    print("k,profiles,distinct:",k,len(pol),len(gs),
          "min endpoints:", min(g[0] for g in gs),min(g[-1] for g in gs),
          "separators and signed cleared minima:",cert,flush=True)
    if cert is None:
        import sympy as sp
        t = sp.Symbol("t")
        bad = []
        for p,g in pol.items():
            q = sp.Poly.from_list(list(reversed(g)),gens=t).sqf_part()
            nr = q.count_roots(-sp.oo,0)
            if nr != q.degree():
                bad.append((p,g,q.degree(),nr))
                break
        print("first Sturm deficit:",bad,flush=True)
    S = {p:Fraction(disc(g),(g[0]*g[-1])**(len(g)-2)) for p,g in pol.items()}
    trend = Counter()
    for p in pol:
        moves = set()
        for i in range(len(p)):
            if p[i]==k:
                continue
            for j in range(i+1,len(p)):
                q = list(p)
                q[i] += 1
                q[j] -= 1
                moves.add(tuple(sorted(filter(None,q),reverse=True)))
        for q in moves:
            trend[(S[q]>S[p])-(S[q]<S[p])] += 1
    lo,hi = min(S,key=S.get),max(S,key=S.get)
    print("min normalized discriminant:",lo,str(S[lo]),"gamma:",pol[lo])
    print("max normalized discriminant:",hi,str(S[hi]),"gamma:",pol[hi])
    print("concentrating one incidence; sign of normalized discriminant change:",dict(trend))
    print("gamma basis (no line, then one slope h=1..k):",basis,flush=True)
```
