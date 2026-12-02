```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
from math import comb, gcd, prod
from time import monotonic
from fractions import Fraction
from sympy import Poly, ZZ, symbols
from sympy.external.gmpy import MPZ, GROUND_TYPES

# Regenerate and test in the same process; no files from earlier runs needed.
R = 24
x = symbols("x")
types, rk, idx = [], [], {}
for r in range(R+1):
    for d in range(r//2+1):
        p = r-2*d
        for a in range(p//3+1):
            for b in range(a,(p-a)//2+1):
                ns = (d+a,d+b,d+p-a-b)
                for perm in set(permutations(ns)):
                    idx[d,*perm] = len(types)
                types.append((d,*ns))
                rk.append(r)

def polynomials(q):
    @cache
    def G(n,k):
        if not 0 <= k <= n:
            return 0
        if k in (0,n):
            return 1
        return G(n-1,k-1)+q**k*G(n-1,k)

    @cache
    def ext(n,d,s):
        return [(s+j,G(n-d,j)*q**((d-s)*j)) for j in range(n-d+1)]

    gl = [prod(q**g-q**j for j in range(g)) for g in range(R//2+1)]

    @cache
    def traces(d):
        rows = []
        for t in range(d+1):
            h = d-t
            for a in range(h+1):
                for b in range(h-a+1):
                    ab = G(d,t)*G(h,a)*G(h-a,b)*q**(a*b)
                    for c in range(h-max(a,b)+1):
                        z = sum(G(a,g)*G(b,g)*gl[g]*G(h-a-b,c-g)
                                * q**((a+b-g)*(c-g))
                                for g in range(max(0,c-h+a+b),min(a,b,c)+1))
                        if z:
                            rows.append((t,t+a,t+b,t+c,ab*z))
        return rows

    bits = (4**R*prod(G(j,1) for j in range(1,R+1))).bit_length()
    mask = (1<<bits)-1
    F, mu = [1], [1]
    for i,(d,a,b,c) in enumerate(types[1:],1):
        r = rk[i]
        counts = defaultdict(int)
        for t,s1,s2,s3,m in traces(d):
            e2,e3 = ext(b,d,s2),ext(c,d,s3)
            for w1,v1 in ext(a,d,s1):
                v = m*v1
                for w2,v2 in e2:
                    vv = v*v2
                    for w3,v3 in e3:
                        counts[idx[t,w1,w2,w3]] += vv*v3
        assert counts.pop(i) == 1 and counts[0] == 1
        assert sum(m for j,m in counts.items() if rk[j] == 1)+(r == 1) == sum(G(n,1) for n in (a,b,c))
        mu.append(-sum(m*mu[j] for j,m in counts.items()))
        z = [0]*(r+1)
        for j,m in counts.items():
            k = r-rk[j]
            assert k > 0
            z[k] += m*F[j]
        for k in range(2,r+1,2):
            z[k] = -z[k]
        shifted = sum(v << (k*bits) for k,v in enumerate(z))
        packed,rem = divmod(shifted-sum(z),mask)
        assert not rem
        F.append(packed+shifted)
        h = [(packed>>(j*bits)) & mask for j in range(r)]
        assert packed>>(r*bits) == 0 and h == h[::-1] and h[0] == (-1)**r*mu[i] > 0
        if d and r >= 9:
            yield (q,d,a,b,c),h

def primitive(a):
    g = gcd(*map(int,a))
    return [MPZ(v//g) for v in a]

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v]
    return sum(u != v for u,v in zip(signs,signs[1:]))

def endpoints(chain):
    return (len(chain[0])-1,
            variations([(-1)**(len(p)-1)*p[0] for p in chain]),
            variations([p[-1] for p in chain]),
            variations([p[0] for p in chain]))

def general_sturm(h):
    p = Poly.from_list(h[::-1],gens=x,domain=ZZ).sqf_part()
    a = primitive(p.all_coeffs())
    n = len(a)-1
    b = primitive([a[j]*(n-j) for j in range(n)])
    seq = [a,b]
    while len(b) > 1:
        w = a[:]
        while len(w) >= len(b):
            lead,scale = w[0]*(1 if b[0]>0 else -1),abs(b[0])
            w = [scale*c for c in w]
            for j,c in enumerate(b):
                w[j] -= lead*c
            while w and not w[0]:
                w.pop(0)
            if w:
                w = primitive(w)
        assert w
        a,b = b,[-c for c in w]
        seq.append(b)
    return endpoints(seq)

def full_sturm(h):
    # Regular-degree subresultant PRS. Each new row is a POSITIVE
    # multiple of the negative ordinary remainder, even for negative LCs.
    a = primitive(h[::-1])
    n = len(a)-1
    b = primitive([a[j]*(n-j) for j in range(n)])
    seq,divisor = [a,b],1
    while len(b)>1:
        u,v = a[0],b[0]
        e,uv,vv = v*a[1]-u*b[1],u*v,v*v
        pad = b+[0]
        w = []
        for j in range(len(b)-1):
            value,rem = divmod(uv*pad[j+2]+e*b[j+1]-vv*a[j+2],divisor)
            assert not rem
            w.append(value)
        if not w[0]:
            return general_sturm(h)
        seq.append(w)
        a,b,divisor = b,w,vv
    # Nonzero constant last remainder certifies h is already square-free.
    return endpoints(seq)

def gamma(h):
    D = len(h)-1
    g = []
    for j in range(D//2+1):
        g.append(h[j]-sum(v*comb(D-2*i,j-i) for i,v in enumerate(g)))
    return g

def run():
    start = monotonic()
    print("backend:",GROUND_TYPES,flush=True)
    for q in (2,3,4,5):
        counts,byrank = Counter(),Counter()
        best = None
        for par,h in polynomials(q):
            _,d,a,b,c = par
            r = len(h)
            s,vm,v0,vp = full_sturm(h)
            if vm-v0 != s or v0 != vp:
                print("DEFICIT",par,"H* ascending",h,"(sqf degree,V-,V0,V+)",(s,vm,v0,vp),flush=True)
                return
            byrank[r] += 1
            counts["simple"] += (s == r-1)
            counts["unequal, 1<d<min"] += (1<d<a and a<c)
            counts["all distinct, 1<d<min"] += (1<d<a<b<c)
            g = gamma(h)
            assert min(g)>0
            ratios = [(Fraction(g[j]**2,g[j-1]*g[j+1]),j) for j in range(1,len(g)-1)]
            ratio,j = min(ratios)
            counts["some gamma ratio < 4"] += (ratio<4)
            if best is None or ratio<best[0]:
                best = (ratio,par,j)
            if par == (2,2,3,4,5):
                print("Anchor:",par,"H*",h,"gamma",g,"Sturm",(s,vm,v0,vp),flush=True)
            if q==2 and byrank[r]==1 and r in (16,20,23,24):
                print("Reached rank",r,"after",round(monotonic()-start,1),"s",flush=True)
        assert sum(byrank.values())==1651
        print("q",q,"tested",sum(byrank.values()),"by rank",list(byrank.values()),
              "counts",dict(counts),"minimum floor(10^6 * gamma ratio)",
              (10**6*best[0])//1,"at",best[1:],"elapsed",round(monotonic()-start,1),flush=True)
run()
```
