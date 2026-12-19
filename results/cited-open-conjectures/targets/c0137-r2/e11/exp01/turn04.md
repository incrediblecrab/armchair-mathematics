```python
from collections import Counter
from functools import lru_cache
from math import comb
from time import monotonic
import warnings
import numpy as np
import sympy as sp
from sympy.utilities.exceptions import SymPyDeprecationWarning

warnings.filterwarnings("ignore", category=SymPyDeprecationWarning)
start = monotonic()
x,t = sp.symbols("x t")
raw = """
149 298  167 334  179 358  181 297  181 594  187 374  191 382  215 430
243 486  261 522  275 500  292 444  292 504  296 504  297 362  344 392
356 460  356 552  362 594  375 750  400 440  400 600  429 858  436 684
441 508  444 456  465 930  482 616  482 792  488 616  488 792  496 616
496 792  500 550  508 882  513 652  516 588  567 652  576 612  628 676
632 948  640 1020  648 756  652 1026  652 1134  688 784  704 984  795 1590
800 880  812 860  825 1100  832 1040  832 1680  880 984  975 1220  975 1240
975 1300  975 1400  975 1446  975 1464  975 1476  975 1488  975 1584
975 1800  1032 1176  1100 1650  1120 1440  1120 1680  1220 1950  1221 2442
1240 1950  1300 1950  1332 1368  1400 1950  1446 1950  1456 2220  1464 1950
1476 1950  1488 1950  1510 1812  1520 2220  1520 2280  1564 1840  1584 1950
1660 1992  1752 2520  1800 1950  1820 2340  1848 2100  1884 2028  1900 2232
2080 3120  2184 2220  2184 2340  2240 2880  2880 3120  3276 3420  3660 3720
3720 3960  3900 4620  4004 5208  4550 5550  4760 6120  5016 5148  5124 5550
5160 5880  5166 5550  5208 5550  5544 5550  5550 5850  5550 6300  5940 6300
"""
it = iter(map(int,raw.split()))
pairs = list(zip(it,it,strict=True))
assert len(pairs)==len(set(pairs))==112
def poly(a,z=t):
    return sp.Poly.from_list(list(reversed(a)),gens=z,domain=sp.ZZ)
def asc(F):
    return list(map(int,reversed(F.all_coeffs())))

@lru_cache(None)
def low(j):
    k = int(sp.totient(j))//2
    a = [1]+[0]*k
    ds = [(j,1)]
    for p in sp.factorint(j):
        ds += [(d//p,-s) for d,s in ds]
    for d,s in ds:
        if s==1:
            for i in range(k,d-1,-1): a[i] -= a[i-d]
        else:
            for i in range(d,k+1): a[i] += a[i-d]
    return a
L = [[2],[0,1]]
while len(L)<=max(len(low(n))-1 for n,m in pairs):
    a,b = L[-2:]
    v = [0]+b
    for i,c in enumerate(a): v[i] -= c
    L.append(v)
@lru_cache(None)
def trace(j):
    a = low(j)
    r = [a[-1]]+[0]*(len(a)-1)
    for h,c in enumerate(reversed(a[:-1]),1):
        if c:
            for i,v in enumerate(L[h]): r[i] += c*v
    return poly(r)
def lift(G):
    k = G.degree()
    a = [0]*(2*k+1)
    for (i,),v in G.terms():
        for j in range(i+1): a[k-i+2*j] += int(v)*comb(i,j)
    return poly(a,x)

# All real cyclotomic traces of degree <=8: phi(j)>=sqrt(j/2).
tors = [(j,trace(j)) for j in range(3,513) if sp.totient(j)<=16]
for j,g in tors:
    assert lift(g)==sp.cyclotomic_poly(j,x,polys=True)

def trim(a):
    return np.trim_zeros(a,"b")
def arr(a):
    return np.asarray(a,dtype=np.int64)
def qr(a,b,p):
    assert len(b)
    r = a.copy()
    d = len(b)-1
    inv = pow(int(b[-1]),-1,p)
    q = np.zeros(max(0,len(a)-d),dtype=np.int64)
    for i in range(len(q)-1,-1,-1):
        c = int(r[i+d])*inv%p
        if c: r[i:i+d+1] -= c*b
        q[i] = c
    return trim(q),trim(r[:d]%p)
def gcd(a,b,p):
    while len(b): a,b = b,qr(a,b,p)[1]
    return a*pow(int(a[-1]),-1,p)%p
def modular_octics(T,p):
    F = trim(arr([v%p for v in T]))
    X = arr([0,1])
    y = X
    old = arr([1])
    facs = []
    for k in range(1,9):
        # y = t^(p^k) modulo F.
        v = np.zeros((len(y)-1)*p+1 if len(y) else 0,dtype=np.int64)
        v[::p] = y
        y = qr(v,F,p)[1]
        z = np.zeros(max(2,len(y)),dtype=np.int64)
        z[:len(y)] = y
        z[1] = (z[1]-1)%p
        b = gcd(F,trim(z),p)
        common = gcd(b,old,p)
        b,r = qr(b,common,p)
        assert not len(r)
        if len(b)==1: continue
        if len(b)>97: return None
        old = np.convolve(old,b)%p
        B = sp.Poly.from_list(b[::-1].tolist(),gens=t,modulus=p)
        for f,e in B.factor_list()[1]:
            assert e==1 and f.degree()==k
            g = arr([v%p for v in asc(f)])
            mult = 0
            h = F
            while mult<8//k:
                h,r = qr(h,g,p)
                if len(r): break
                mult += 1
            assert mult
            facs.append((g,mult))
    opts = [[arr([1])]]+[[] for _ in range(8)]
    for g,e in facs:
        k = len(g)-1
        for d in range(8-k,-1,-1):
            for b in opts[d]:
                v = b
                for a in range(1,min(e,(8-d)//k)+1):
                    v = np.convolve(v,g)%p
                    opts[d+a*k].append(v)
        if sum(map(len,opts))>2500: return None
    return opts[8]

def monic_rem(a,g,q):
    # Horner reduction over Z/q, also when q is a prime power.
    k = len(g)-1
    r = [0]*k
    for v in reversed(a):
        top = r[-1]
        r = [(v-top*g[0])%q]+[(r[i-1]-top*g[i])%q for i in range(1,k)]
    return r
def rational_octics(T,p,bound):
    a = asc(T)
    opts = modular_octics(a,p)
    if opts is None or len(opts)>90: return None
    F = arr([v%p for v in a])
    lifts = []
    for b in opts:
        h,r = qr(F,b,p)
        assert not len(r)
        h = qr(h,b,p)[1]
        if len(gcd(b,h,p))!=1: return None
        B = sp.Poly.from_list(b[::-1].tolist(),gens=t,modulus=p)
        H = sp.Poly.from_list(h[::-1].tolist(),gens=t,modulus=p)
        hi = [z%p for z in asc(sp.invert(H,B))]
        lifts.append((b.tolist(),hi))

    found = set()
    for b,hi in lifts:
        g = b[:]
        q = p
        while q<=2*bound:
            rem = monic_rem(a,g,q*p)
            assert all(v%q==0 for v in rem)
            delta = monic_rem(np.convolve(arr([v//q for v in rem]),arr(hi)).tolist(),b,p)
            for i in range(8): g[i] += q*delta[i]
            q *= p
        # The leading coefficient of a primitive rational divisor is 1 or 2.
        # Recover 2 times its monic normalization in either case.
        v = [(2*z+q//2)%q-q//2 for z in g[:-1]]+[2]
        G = poly(v).primitive()[1]
        if not T.rem(G) and G.is_irreducible:
            found.add(G)
    return found

stats, primes_used = Counter(),Counter()
unresolved, actual, hit = [],[],[]
for idx,(n,m) in enumerate(pairs):
    if monotonic()-start>255:
        unresolved.extend(pairs[idx:])
        break
    a,b = low(n),low(m)
    assert len(a)==len(b)
    s = [u+v for u,v in zip(a,b)]
    s += s[-2::-1]
    # Exact Cauchy radius for THIS sum. By reciprocity each trace root
    # satisfies |t| < R+1, bounding coefficients of every octic divisor.
    R = 2
    while sum(abs(v)*R**i for i,v in enumerate(s[:-1]))>=2*R**(len(s)-1):
        R += 1
    bound = max(2*comb(8,i)*(R+1)**(8-i) for i in range(8))
    T = trace(n)+trace(m)
    original = T
    cy8 = []
    for j,g in tors:
        while T.degree()>=g.degree():
            h,r = T.div(g)
            if r: break
            T = h.set_domain(sp.ZZ)
            if g.degree()==8: cy8.append(j)
    if T.degree()<8:
        ans = set()
        stats["remaining_degree_below_8"] += 1
    elif T.degree()<=70:
        ans = {g for g,e in T.factor_list()[1] if g.degree()==8}
        stats["direct_Q_factorizations"] += 1
    else:
        ans = None
        for p in (7,11,3,5,13,17,19,23,29,31):
            ans = rational_octics(T,p,bound)
            if ans is not None:
                primes_used[p] += 1
                break
        if ans is None:
            unresolved.append((n,m))
            continue
        stats["bounded_Hensel_Q_factorizations_in_degree_8"] += 1
    stats["completed_pairs"] += 1
    stats["cyclotomic_trace_octics_with_multiplicity"] += len(cy8)
    for G in ans:
        Q = original
        e = 0
        while not Q.rem(G):
            e += 1
            Q = Q.exquo(G)
        H = lift(G)
        ff = H.factor_list()[1]
        stats["noncyclotomic_trace_octics_with_multiplicity"] += e
        actual.append((n,m,e,G.as_expr(),[(f.degree(),k) for f,k in ff]))
        if len(ff)==1:
            assert ff[0][0].degree()==16 and ff[0][1]==1
            continue
        assert sorted((f.degree(),k) for f,k in ff)==[(8,1),(8,1)]
        f,g = [v for v,k in ff]
        assert poly(f.all_coeffs(),x).monic()==g.monic() and f.monic()!=g.monic()
        S = poly(s,x)
        C = sp.Poly(1,x,domain=sp.ZZ)
        for v,k in S.factor_list()[1]:
            if v.is_cyclotomic: C *= v**k
        res = S.exquo(C)
        assert not res.rem(f) and not res.rem(g)
        hit.append((n,m))
        print("COUNTEREXAMPLE:",n,m,"G:",G.as_expr(),"f,g:",f.as_expr(),g.as_expr(),
              "cyclotomic part:",C.as_expr(),"residual:",res.as_expr(),flush=True)
    if (idx+1)%25==0:
        print("processed",idx+1,"seconds",round(monotonic()-start,1),flush=True)
print("D>128 final-stage audit:",dict(stats),"Hensel certificate primes:",dict(primes_used))
print("noncyclotomic trace octics:",actual)
print("split lifts:",hit,"unresolved:",unresolved,"seconds:",round(monotonic()-start,2))
```
