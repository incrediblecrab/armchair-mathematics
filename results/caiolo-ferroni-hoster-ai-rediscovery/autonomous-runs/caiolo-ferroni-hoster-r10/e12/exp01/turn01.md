```python
from math import comb, factorial, frexp, ldexp, sqrt
from fractions import Fraction
from functools import cache
from collections import Counter
from itertools import combinations
import sympy as sp

X = sp.Symbol("x")
F = [factorial(i) for i in range(31)]
pairs = ((0, 1), (0, 2), (1, 2))

def flags(A, Q):
    # N[l,p] counts incidences, not point-line-plane flags.
    t, *edges = Q
    N = Counter()
    ordinary = A[0]*A[1]*A[2] + 2*t
    for (j,k), e in zip(pairs, edges):
        i = 3-j-k
        s, b, c = A[i], A[j], A[k]
        m = e+t
        ordinary -= s*m
        single = b+c-2*m
        N[s,s+1] += single
        N[2,s+1] += s*single
        N[s,s+2] += m
        N[2,s+2] += (2*s+1)*e + (2*s-2)*t
        N[3,s+2] += t
    N[2,3] += 3*ordinary
    assert ordinary >= 0 and min(N.values()) >= 0
    return N

def bits(n):
    return 2*F[n].bit_length() + 3*n + 8

@cache
def word_value(n, i, j):
    # Primal greedy rank gains at 1,2,i,j. The reversed complementary
    # word is the greedy rank word of the dual in reverse order.
    zeros = {n-1, n-2, n-i, n-j}
    r = [0]
    for k in range(n):
        r.append(r[-1] + (k not in zeros))
    first = [n]*(n+1)
    for k in reversed(range(n)):
        first[k] = first[k+1] if k in zeros else k
    b = bits(n)
    B = 1 << b
    h = [1]
    for end in range(1,n+1):
        v = 0
        for start in range(end):
            d = r[end]-r[start]
            if not d:
                continue
            size = end-start
            z = first[start]-start
            # Enforce closure in the next set by inclusion-exclusion.
            # Sum_{c=0}^z (-1)^c C(size,c) = (-1)^z C(size-1,z).
            k = comb(end,start)*comb(size-1,z)
            if (z+d+1) % 2:
                k = -k
            a = k*h[start]
            # -D on ordinary steps, V-D on the final step.
            v += (a << (b*(d+int(end<n)))) - a
        q, rem = divmod(v, B-1)
        assert not rem
        h.append(q)
    return h[-1]

@cache
def flag_value(n,l,p):
    # One incident l-line/p-plane gives l choices of first point.
    val = mass = 0
    for i in range(3,l+2):
        a = l*(l-1)*(p-l)*(n-p)*F[l-2]//F[l-i+1]
        for j in range(i+1,p+2):
            k = a*(F[p-i]//F[p-j+1])*F[n-j]
            val += k*word_value(n,i,j)
            mass += k
    return val, mass

def to_gamma(n,h):
    b = bits(n)
    B = 1 << b
    deg = n-5
    coeff = []
    for _ in range(deg+1):
        c = h % B
        if 2*c > B:
            c -= B
        coeff.append(c)
        h = (h-c) >> b
    assert not h and coeff == coeff[::-1]
    g = []
    for k in range(deg//2+1):
        g.append(coeff[k]-sum(v*comb(deg-2*j,k-j)
                              for j,v in enumerate(g)))
    return tuple(g)

def gamma(n,N):
    val = mass = 0
    for (l,p), count in N.items():
        if count:
            v,m = flag_value(n,l,p)
            val += count*v
            mass += count*m
    assert mass == F[n]
    val, rem = divmod(val,F[n])
    assert not rem
    return to_gamma(n,val)

def direct(A,Q):
    # Independent DH*=V computation on actual cyclic complements.
    t,*es = Q
    labs = [[] for _ in A]
    label = 0
    for group,count in [((0,1,2),t),*zip(pairs,es)]:
        for _ in range(count):
            for i in group:
                labs[i].append(label)
            label += 1
    for i,s in enumerate(A):
        while len(labs[i]) < s:
            labs[i].append(label)
            label += 1
    cols = ([(1,v,0,0) for v in labs[0]] +
            [(0,0,1,v) for v in labs[1]] +
            [(1,v,1,v) for v in labs[2]])
    n = len(cols)
    def indep(I):
        basis = []
        for i in I:
            v = cols[i]
            for p,u in basis:
                if v[p]:
                    v = tuple(u[p]*a-v[p]*c for a,c in zip(v,u))
            if not any(v):
                return False
            basis.append((next(k for k,a in enumerate(v) if a),v))
        return True
    size = 1 << n
    rank = bytearray(size)
    for k in range(1,5):
        for I in combinations(range(n),k):
            if indep(I):
                rank[sum(1<<j for j in I)] = k
    for i in range(n):
        u = 1 << i
        for s in range(size):
            if s & u and rank[s^u] > rank[s]:
                rank[s] = rank[s^u]
    B = 1 << bits(n)
    D = [(-1)**u*((B**(u+1)-1)//(B-1)) for u in range(n-3)]
    V = [(-B)**u for u in range(n-3)]
    h = [None]*size
    nu = [s.bit_count()-rank[s] for s in range(size)]
    h[0] = 1
    for s in range(1,size):
        a = s
        while a:
            bit = a & -a
            if rank[s^bit] < rank[s]:
                break
            a ^= bit
        if a:
            continue
        sums = [0]*(nu[s]+1)
        a = (s-1)&s
        while a:
            if h[a] is not None:
                sums[nu[s]-nu[a]] += h[a]
            a = (a-1)&s
        sums[nu[s]] += 1
        h[s] = V[nu[s]]-sum(k*c for k,c in zip(D,sums))
    return labs, sum(v is not None for v in h), to_gamma(n,h[-1])

def polys(g):
    return sp.Poly.from_list(list(reversed(g)),X,domain=sp.ZZ)

def cuts_for(n,g):
    d = len(g)-1
    intervals = polys(g).intervals(eps=sp.Rational(1,2**(2*n+16)))
    assert len(intervals)==d and all(m==1 and h<0 for (l,h),m in intervals)
    roots = sorted(float(-(l+h)/2) for (l,h),m in intervals)
    cuts = [Fraction(0)]
    for a,b in zip(roots,roots[1:]):
        z = sqrt(a*b)
        exp = frexp(z)[1]-10
        cuts.append(Fraction(round(ldexp(z,-exp)))*Fraction(2)**exp)
    forms = [tuple((-1)**j*(-c.numerator)**k*c.denominator**(d-k)
                   for k in range(d+1)) for j,c in enumerate(cuts)]
    return cuts+[None], forms+[(0,)*d+(1,)]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def profiles(A, extreme):
    a,b,c = A
    for t in range(a+1):
        for u in range(a-t+1):
            hi = a-t-u
            # At fixed t,e12=u the feasible polygon is integral.
            # Its upper e23 boundary changes slope only at v=c-b+u.
            vs = sorted({0,hi,min(hi,c-b+u)}) if extreme else range(hi+1)
            for v in vs:
                top = min(b-t-u,c-t-v)
                ws = sorted({0,top}) if extreme else range(top+1)
                for w in ws:
                    yield t,u,v,w

def affine(Q,base,diffs):
    return tuple(b+sum(q*v for q,v in zip(Q,col))
                 for b,col in zip(base,zip(*diffs)))

Z = (0,0,0,0)
A = (4,5,5)
for Q in ((0,2,2,2),(2,0,0,0)):
    labs,nflats,g = direct(A,Q)
    assert g == gamma(14,flags(A,Q))
    print("equal pair-match control:", A,Q,"labels",labs,"dual flats",nflats,
          "ascending Gamma",g,flush=True)

total = Counter()
weakest = None
for n in range(14,31):
    unif = gamma(n,{(2,3):3*comb(n,3)})
    cuts,forms = cuts_for(n,unif)
    ref = [dot(f,unif) for f in forms]
    assert min(ref)>0
    stat = Counter()
    worst = None
    for a in range(3,n//3+1):
        for b in range(a,(n-a)//2+1):
            A = (a,b,n-a-b)
            base = gamma(n,flags(A,Z))
            diffs = []
            for j in range(4):
                unit = tuple(int(k==j) for k in range(4))
                g = gamma(n,flags(A,unit))
                diffs.append(tuple(x-y for x,y in zip(g,base)))
            stat["lengths"] += 1
            stat["profiles"] += sum(1 for _ in profiles(A,False))
            ends = list(profiles(A,True))
            stat["endpoint_profiles"] += len(ends)
            bad = []
            for j,(f,R) in enumerate(zip(forms,ref)):
                v0 = dot(f,base)
                dt,du,dv,dw = slopes = tuple(dot(f,d) for d in diffs)
                # Compare one triangle against three disjoint edges,
                # keeping all three pair-match counts unchanged.
                stat["triangle_merge_lowers"] += int(dt < du+dv+dw)
                stat["triangle_merge_raises"] += int(dt > du+dv+dw)
                stat["triangle_merge_equal"] += int(dt == du+dv+dw)
                val,Q = min((v0+t*dt+u*du+v*dv+w*dw,(t,u,v,w))
                            for t,u,v,w in ends)
                stat["separator_minima"] += 1
                stat["lower_than_no_matches"] += int(val<v0)
                ratio = Fraction(val,R)
                if worst is None or ratio < worst[0]:
                    worst = ratio,A,Q,j
                if val<=0:
                    bad.append((v0,slopes))
            if bad:
                for Q in profiles(A,False):
                    if all(v0+dot(Q,s)>0 for v0,s in bad):
                        continue
                    g = affine(Q,base,diffs)
                    p = polys(g).sqf_part()
                    count = p.count_roots(-sp.oo,0)
                    stat["sturm_profiles"] += 1
                    if count < p.degree():
                        print("CANDIDATE needing direct certification:",A,Q,
                              "Gamma",g,"square-free Gamma degree and count",
                              p.degree(),count,flush=True)
                        if n<=17:
                            print("direct",direct(A,Q),flush=True)
                        raise SystemExit
    ratio,A,Q,j = worst
    if weakest is None or ratio < weakest[0]:
        weakest = ratio,n,A,Q,j,cuts[j]
    print(n,dict(stat),"weakest/uniform",str(ratio),
          "at",A,Q,"cut magnitude",cuts[j],flush=True)
    if n in (14,30):
        print("cut magnitudes",list(map(str,cuts)),flush=True)
        if n==14:
            print("weakest direct",direct(A,Q),flush=True)
    total.update(stat)
    word_value.cache_clear()
    flag_value.cache_clear()
print("TOTAL",dict(total),"GLOBAL WEAKEST",weakest,flush=True)
```
