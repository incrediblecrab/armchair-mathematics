```python
from collections import Counter, defaultdict
from functools import cache
from math import comb
import sympy as sp

z = sp.Symbol("z")

# T=(s,b,e): polar rank 2s, radical dimension b, and e=0 if Q|rad != 0,
# otherwise e is the Arf sign.
def dim(T):
    return 2*T[0] + T[1]

def level(T, c):
    s, b, e = T
    return ((1 << dim(T)) + (-1)**c * e * (1 << (s+b))) // 2

def qval(T, v):
    s, b, e = T
    x = v & ((1 << s)-1)
    y = (v >> s) & ((1 << s)-1)
    q = (x & y).bit_count() & 1
    if e == -1:
        q ^= (x ^ y) & 1
    elif e == 0:
        q ^= (v >> (2*s)) & 1
    return q

@cache
def hypers(T):
    s, b, e = T
    n = dim(T)
    w = [1-2*qval(T,v) for v in range(1 << n)]
    step = 1
    while step < len(w):
        for i in range(0,len(w),2*step):
            for j in range(i,i+step):
                w[j], w[j+step] = w[j]+w[j+step], w[j]-w[j+step]
        step *= 2
    assert w[0] == e * (1 << (s+b))
    out = Counter()
    for a in range(1,1 << n):
        # If a hits the radical, its kernel projects onto the symplectic
        # quotient; otherwise restriction there loses two in polar rank.
        p, k = (s,b-1) if a >> (2*s) else (s-1,b+1)
        imbalance = (w[0]+w[a]) // 2
        sign = (imbalance > 0) - (imbalance < 0)
        assert p >= 0 and k >= 0 and imbalance == sign * (1 << (p+k))
        assert sign or k > 0
        out[p,k,sign] += 1
    assert sum(out.values()) == (1 << n)-1
    return out

@cache
def gaussian(n,k):
    if k == 0 or k == n:
        return 1
    return gaussian(n-1,k-1) + (1 << k)*gaussian(n-1,k)

@cache
def subs(T):
    n = dim(T)
    walk = {T:1}
    out = {T:1}
    denom = 1
    for d in range(1,n+1):
        next_walk = Counter()
        for U,m in walk.items():
            for V,h in hypers(U).items():
                next_walk[V] += m*h
        walk = next_walk
        denom *= (1 << d)-1
        assert all(m % denom == 0 for m in walk.values())
        row = {U:m//denom for U,m in walk.items()}
        assert sum(row.values()) == gaussian(n,d)
        out.update(row)
    return out

@cache
def spans(T,c):
    predicted = all(level(U,c) < level(T,c) for U in hypers(T))
    pivots = {}
    for v in range(1,1 << dim(T)):
        if qval(T,v) != c:
            continue
        while v:
            i = v.bit_length()-1
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
        if len(pivots) == dim(T):
            break
    assert predicted == (len(pivots) == dim(T))
    return predicted

@cache
def flats(T,c):
    return {U:m for U,m in subs(T).items() if spans(U,c)}

@cache
def augmented(T,c):
    n = dim(T)
    if n == 0:
        return (1,)
    out = [0]*(n+1)
    for U,m in flats(T,c).items():
        d = n-dim(U)
        if not d:
            continue
        scale = -(-1)**d * m
        for j,v in enumerate(augmented(U,c)):
            for k in range(d+1):
                out[j+k] += scale*v
    assert out == out[::-1]
    return tuple(out)

def chow(T,c):
    n = dim(T)
    out = [0]*(n+1)
    for U,m in flats(T,c).items():
        d = n-dim(U)
        for j,v in enumerate(augmented(U,c)):
            out[d+j] += (-1)**d*m*v
    assert out.pop() == 0 and out == out[::-1]
    return tuple(out)

def gamma(H):
    D = len(H)-1
    g = []
    rem = list(H)
    for j in range(D//2+1):
        g.append(rem[j])
        for k in range(D-2*j+1):
            rem[j+k] -= g[-1]*comb(D-2*j,k)
    assert not any(rem)
    return tuple(g)

@cache
def flag_f(T,c):
    n = dim(T)
    f = [0]*(1 << max(0,n-1))
    f[0] = 1
    for U,m in flats(T,c).items():
        k = dim(U)
        if 0 < k < n:
            bit = 1 << (k-1)
            for mask,v in enumerate(flag_f(U,c)):
                f[bit | mask] += m*v
    return tuple(f)

def flag_gamma(T,c):
    n = dim(T)
    beta = list(flag_f(T,c))
    full = len(beta)-1
    for j in range(n-1):
        bit = 1 << j
        for m in range(bit,len(beta)):
            if m & bit:
                beta[m] -= beta[m ^ bit]
    assert min(beta) >= 0
    g = [0]*((n-1)//2+1)
    for S in range(1 << (n-2)):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[full ^ S]
    return tuple(g)

def pick_cut(lo,hi):
    if lo >= hi:
        return None
    opts = [-sp.Integer(2)**k for k in range(-60,31)]
    opts = [q for q in opts if lo < q < hi]
    if opts:
        return min(opts,key=lambda q:max(lo/q,q/hi))
    for den in range(1,10001):
        q = sp.Rational(sp.floor(lo*den)+1,den)
        if q < hi:
            return q
    return (lo+hi)/2

data = {}
groups = defaultdict(list)
for h in range(2,7):
    for t in range(4):
        r = 2*h+t
        if not 7 <= r <= 14:
            continue
        for e in (1,-1):
            T = (h,t,e)
            for c in (0,1):
                key = (h,t,e,c)
                assert spans(T,c)
                H = chow(T,c)
                g = gamma(H)
                assert flag_gamma(T,c) == g
                P = sp.Poly.from_list(list(reversed(g)),z,domain="ZZ")
                iso = P.intervals(eps=sp.Rational(1,1 << 44))
                if sum(mult for _,mult in iso) < P.degree() or any(a >= 0 for (a,b),_ in iso):
                    print("CANDIDATE",key,"H ascending",H,"G ascending",g,flush=True)
                    for f,m in P.sqf_list()[1]:
                        print("square-free factor",f.as_expr(),"multiplicity",m,
                              "negative roots",f.count_roots(-sp.oo,0),
                              "positive roots",f.count_roots(0,sp.oo),
                              "zero value",f.eval(0),flush=True)
                    raise SystemExit
                assert len(iso) == P.degree() == (r-1)//2
                assert all(b < 0 and mult == 1 for (a,b),mult in iso)
                assert g[0] > 0 and g[-1] > 0
                intervals = [ab for ab,_ in iso]
                data[key] = (P,intervals)
                groups[r].append(key)
                if h == 2:
                    byrank = Counter()
                    for U,m in flats(T,c).items():
                        byrank[dim(U)] += m
                    print("rank7 example",key,"columns",level(T,c)-(c==0),
                          "flats",[byrank[k] for k in range(r+1)],
                          "G",g,"H",H)

print("cases",len(data),"distinct G",len({P for P,I in data.values()}))
for r,keys in sorted(groups.items()):
    d = (r-1)//2
    cuts = []
    for i in range(d-1):
        lo = max(data[k][1][i][1] for k in keys)
        hi = min(data[k][1][i+1][0] for k in keys)
        cuts.append(pick_cut(lo,hi))
    mins = []
    for j,q in enumerate(cuts,1):
        if q is not None:
            vals = [(-1)**(d-j) * q.q**d * data[k][0].eval(q) for k in keys]
            assert min(vals) > 0 and all(v.is_Integer for v in vals)
            mins.append(min(vals))
    print("rank",r,"cases",len(keys),"distinct",len({data[k][0] for k in keys}),
          "common cuts (left to right)",cuts)
    if r == 7:
        print("rank7 minimum signed denominator-cleared evaluations",mins)

for e in (1,-1):
    moves = Counter()
    for h,t,ee,c in data:
        if ee != e or c != 0:
            continue
        A = data[h,t,e,0][1]
        B = data[h,t,e,1][1]
        word = ''.join('R' if a2>b1 else 'L' if b2<a1 else '?'
                       for (a1,b1),(a2,b2) in zip(A,B))
        moves[word] += 1
    print("root shifts c=0 to c=1, Arf sign",e,dict(moves))
```
