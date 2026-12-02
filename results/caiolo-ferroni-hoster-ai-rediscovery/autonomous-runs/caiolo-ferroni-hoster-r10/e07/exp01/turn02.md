```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, gcd
from sympy import Poly, Symbol, ZZ
from sympy.polys.euclidtools import dup_discriminant

t = Symbol("t")
pairs = [(a,b) for a,b in product(range(5,11), repeat=2) if a+b >= 12]

def gammas(q, Q):
    N = q*q+q+1
    # Indices: zero, points of rational support dimensions 1,2,3,
    # planes containing rational vector spaces of dimensions 2,1,0, top.
    ja = [(0,0),(1,1),(1,0),(1,0),(2,2),(2,1),(2,0),(3,3)]
    counts = (N, N*(Q-q), (Q-q)*(Q-q*q))
    up = [{**dict(enumerate(counts+counts, 1)), 7:1},
          {4:q+1, 5:Q-q, 7:1},
          {4:1, 5:q*q, 6:Q-q*q, 7:1},
          {5:N, 6:Q+1-N, 7:1},
          {7:1}, {7:1}, {7:1}, {}]
    # The third point type is absent at Q=q^2; its formal row is unreachable.
    @cache
    def ga(f, n, i):
        if i == 0 or i == n:
            return 1
        return ga(f,n-1,i-1) + f**i*ga(f,n-1,i)
    @cache
    def ext(f,m,i,c):
        return ga(f,m,i)*f**(c*i)
    @cache
    def conv(m,n,J,u):
        p = H(m,n,J)
        s = 0
        out = []
        for v in range(len(p)+u):
            if v < len(p):
                s += p[v]
            if v > u:
                s -= p[v-u-1]
            out.append(s)
        return out
    @cache
    def H(m,n,J):
        j,alpha = ja[J]
        R = m+n+3-j
        if not R:
            return (1,)
        out = [0]*R+[(-1)**R]
        for T,num in ((J,1), *up[J].items()):
            if not num:
                continue
            jp,ap = ja[T]
            for i in range(m+1):
                w1 = num*ext(q,m,i,3-ap)
                for h in range(n+1):
                    u = i+h+jp-j
                    if not u:
                        continue
                    w = w1*ext(Q,n,h,3-jp)*(1 if u%2 else -1)
                    for v,z in enumerate(conv(m-i,n-h,T,u)):
                        out[v] += w*z
        assert out.pop() == 0 and out == out[::-1]
        return tuple(out)
    result = {}
    for a,b in pairs:
        p = list(H(a-3,b-3,0))
        assert p[0] == Q**comb(b,2)*q**(comb(a,2)-3)
        D = a+b-4
        g = []
        for i in range(D//2+1):
            c = p[i]
            g.append(c)
            for v in range(D-2*i+1):
                p[i+v] -= c*comb(D-2*i,v)
        assert not any(p)
        result[a,b] = g
    H.cache_clear()
    conv.cache_clear()
    return result

def newton(vals):
    v = list(vals)
    c = []
    while v:
        c.append(v[0])
        v = [y-x for x,y in zip(v,v[1:])]
    while c and not c[-1]:
        c.pop()
    return c

def ev(c,n):
    return sum(a*comb(n,i) for i,a in enumerate(c) if i <= n)

def consecutive(c, count):
    c = list(c)
    for _ in range(count):
        yield c[0]
        for i in range(len(c)-1):
            c[i] += c[i+1]

def positive_ray(c):
    # For n >= S + deg, every binom(n-S,j) is nonnegative, even for real n.
    assert c and c[-1] > 0
    S = 0
    while True:
        if S:
            w = [comb(S,i) for i in range(min(S,len(c)-1)+1)]
            ok = all(sum(c[j+h]*w[h] for h in range(min(len(w),len(c)-j)))
                     > 0 for j in range(len(c)))
        else:
            ok = c[0] > 0 and min(c) >= 0
        if ok:
            return S+len(c)-1, S
        S = max(1,2*S)

def sturm(g):
    P = Poly.from_list(g[::-1], t, domain=ZZ).sqf_part()
    seq = [P,P.diff()]
    while seq[-1].degree() > 0:
        A,B = seq[-2:]
        C = -A.prem(B if B.LC()>0 else -B)
        assert not C.is_zero
        seq.append(C.primitive()[1])
    def var(vals):
        s = [v>0 for v in vals if v]
        return sum(x!=y for x,y in zip(s,s[1:]))
    return (P.degree(), var([(-1)**p.degree()*p.LC() for p in seq]),
            var([p.eval(0) for p in seq]), var([p.LC() for p in seq]))

for q in (2,3):
    origin = q*q
    # All up-counts are polynomials in Q. For fixed q,a,b every flag
    # projects onto a (possibly repeated) right flag in F_Q^b; the left
    # flags and interleavings have bounded multiplicity independent of Q.
    # Hence each Gamma coefficient has Q-degree <= binom(b,2).
    table = [gammas(q,origin+i) for i in range(46)]
    check = gammas(q,q**5)
    print("sampled coefficient polynomials, base field", q, flush=True)
    stats = Counter()
    direct = Counter()
    maxray = maxshift = failed = 0
    for a,b in pairs:
        B = comb(b,2)
        d = (a+b-4)//2
        C = [newton([row[a,b][i] for row in table[:B+1]]) for i in range(d+1)]
        assert all(ev(c,q**5-origin) == z for c,z in zip(C,check[a,b]))
        content = gcd(*(abs(z) for c in C for z in c))
        Cs = [[z//content for z in c] for c in C]
        # Disc of a degree-d polynomial is homogeneous of degree 2d-2.
        bound = (2*d-2)*B
        disc = newton([int(dup_discriminant(list(reversed(g)),ZZ))
                       for g in zip(*(consecutive(c,bound+1) for c in Cs))])
        assert ev(disc,bound+1) == int(dup_discriminant(
            [ev(c,bound+1) for c in Cs[::-1]],ZZ))
        if not disc or disc[-1] <= 0 or Cs[-1][-1] <= 0:
            print("unexpected asymptotic sign", (q,a,b), flush=True)
            for k in range(2,31):
                g = [ev(c,q**k-origin) for c in C]
                s,vm,vz,vp = sturm(g)
                if vm-vz != s:
                    print("COUNTEREXAMPLE",(q,k,a,b),g,(s,vm,vz,vp), flush=True)
                    break
            failed += 1
            continue
        rays = [positive_ray(c) for c in (disc,Cs[-1],Cs[0])]
        T = origin+max(R for R,S in rays)
        maxshift = max(maxshift,*(S for R,S in rays))
        maxray = max(maxray,T)
        k = 2
        while True:
            Q = q**k
            g = [ev(c,Q-origin) for c in C]
            s,vm,vz,vp = sturm(g)
            direct[k] += 1
            if (s,vm,vz,vp) != (d,d,0,0):
                print("EXCEPTION",(q,k,a,b),"Gamma ascending",g,
                      "sqf degree and variations",(s,vm,vz,vp), flush=True)
                failed += 1
                break
            if Q >= T:
                # The leading coefficient, constant, and discriminant stay
                # positive on [T,infinity), hence the negative root count is fixed.
                stats[d] += 1
                break
            k += 1
        if (a,b) in ((5,7),(10,10)):
            print("ray example",(q,a,b),"disc degree",len(disc)-1,
                  "positive rays (Q start,Newton shift) for disc,LC,constant",
                  [(origin+R,S) for R,S in rays],"last directly tested k",k,flush=True)
    print("ALL EXTENSION DEGREES, q =",q,"families by gamma degree",sorted(stats.items()),
          "max ray threshold",maxray,"max Newton shift",maxshift,
          "direct Sturm checks by k",sorted(direct.items()),"exceptions",failed,flush=True)
```
