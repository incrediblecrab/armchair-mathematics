```python
# Extend the rank-5 test to unbounded ambient dimension and odd field order.
# Certify B^2 > 8AC (stronger than real-rootedness) by forward differences.
from collections import defaultdict, Counter
from functools import lru_cache
from math import comb, prod

types = [(d,k,e) for d in range(5) for k in range(d+1)
         for e in ((1,-1) if k else (1,))]
O = (0,0,1)
U = [tuple((-1)**i * comb(d-i,i) for i in range(d//2+1)) for d in range(6)]

def mul(a,b):
    v = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j] += x*y
    return v

def nums(q,m,e,M,T):
    # (q-1)*isotropic points, 2*square points, 2*nonsquare points.
    # Actual dimension m+2s, T=q^s, input e=actual det character * M^s.
    if m <= 0:
        assert T == 1
        return (0,0,0)
    a = q**(m-1)*T*T
    eps = e*M**(m//2)
    if m%2:
        b = eps*q**(m//2)*T
        return a-1,a+b,a-b
    b = eps*q**(m//2-1)*T
    return a-1+(q-1)*b,a-b,a-b

@lru_cache(None)
def local(q,M):
    ones = [(q**j-1)//(q-1) for j in range(6)]
    points, hyper, lower = {},{},{}
    for t in types:
        d,k,e = t
        h = d-k
        z,a,b = nums(q,k,e,M,1)
        z,a,b = z//(q-1),a//2,b//2
        points[t] = ones[h]+q**h*z,q**h*a,q**h*b
        hp = {}
        if h: hp[d-1,k,e] = q**k*ones[h]
        if z: hp[d-1,k-2,e*M] = z
        if a: hp[d-1,k-1,e] = a
        if b: hp[d-1,k-1,-e] = b
        assert sum(hp.values()) == ones[d]
        hyper[t] = hp
        row = {t:1}
        for j in reversed(range(d)):
            tmp = defaultdict(int)
            for v,m in hp.items():
                for w,c in lower[v].items():
                    if w[0] == j:
                        tmp[w] += m*c
            assert all(c%ones[d-j] == 0 for c in tmp.values())
            row.update((w,c//ones[d-j]) for w,c in tmp.items())
        lower[t] = row

    weights = []
    for mask in range(1,7):
        pts = {t:sum(c for i,c in enumerate(p) if mask & (1<<i))
               for t,p in points.items()}
        L = {}
        terms = []
        for t in types:
            d,k,e = t
            spans = all(pts[t] > pts[v] for v in hyper[t])
            if q >= 5:
                # The only exceptional nonsingular binary zero locus is anisotropic.
                zsp = (k == 0 or k >= 3 or (k == 2 and e == M))
                asp = (k >= 2 or (k == 1 and mask & (2 if e == 1 else 4)))
                assert spans == bool(t == O or ((mask&1) and zsp) or ((mask&6) and asp))
            if not spans:
                continue
            v = [0]*(d//2+1)
            if not d:
                v[0] = 1
            for w,c in lower[t].items():
                if w not in L: continue
                gap = d-w[0]
                for i,b in enumerate(mul(L[w],U[gap])):
                    v[i] += (-1)**(gap+1)*c*b
            L[t] = v
            a = mul(v,U[4-d])
            terms.append((types.index(t),tuple((-1)**d*b for b in a)))
        weights.append(terms)
    return weights

def common(q):
    return 2*q*q*prod(q**i-1 for i in range(1,5))

@lru_cache(None)
def scaling(q,M):
    scal = []
    for d,k,e in types:
        h = d-k
        # Flags in the radical, then orthogonal norm lines with signs 1,...,1,e.
        den = prod(q**i-1 for i in range(1,h+1))
        for j in range(k,0,-1):
            sign = e if j == 1 else 1
            den *= nums(q,j,e,M,1)[1 if sign == 1 else 2]
        s,r = divmod(common(q),den)
        assert not r
        scal.append(s)
    return scal

def scaled_flats(q,M,n,E,T):
    v = []
    for (d,k,e),a in zip(types,scaling(q,M)):
        m,f = n,E
        for i in range(d-k):
            a *= nums(q,m,f,M,T)[0]
            m,f = m-2,f*M
            if not a: break
        if a:
            for j in range(k,0,-1):
                sign = e if j == 1 else 1
                a *= nums(q,m,f,M,T)[1 if sign == 1 else 2]
                m -= 1
                if not a: break
        v.append(a)
    return v

def differences(a):
    a = list(a)
    v = []
    while a:
        v.append(a[0])
        a = [y-x for x,y in zip(a,a[1:])]
    return v

stats = Counter()
firstneg = []
leastpos = None
base3_gamma = {}
for qstart,M in ((3,-1),(5,1),(7,-1)):
    for n in range(5,11):
        # n=5..8 fixed. n=9,10 represent n+2s for every integer s>=0.
        varying = n >= 9
        # D=common(q) has degree 12. Each of at most 4 ambient choices
        # has numerator degree <= n-1 in q and <= 2 in T. The local
        # flag polynomials have q-degree <= binom(4,2)=6.
        dq = 2*(12+4*(n-1)+6)
        tables = defaultdict(list)
        for qi in range(1 if qstart == 3 else dq+2):
            q = qstart+4*qi
            weights = local(q,M)
            bands = defaultdict(list)
            for T in (range(1,19) if varying else (1,)):
                for E in (1,-1):
                    a = scaled_flats(q,M,n,E,T)
                    for mask,terms in enumerate(weights,1):
                        g = [0,0,0]
                        for i,coeff in terms:
                            c = a[i]
                            for j,b in enumerate(coeff):
                                g[j] += c*b
                        A,B,C = g
                        bands[E,mask].append(B*B-8*A*C)
                        if (qstart,qi,n,E,T) == (3,0,5,1,1):
                            assert all(x%common(q) == 0 for x in g)
                            base3_gamma[mask] = tuple(x//common(q) for x in g)
            for (E,mask),v in bands.items():
                a = differences(v)
                if varying:
                    assert a.pop() == 0  # order 17 in T
                for j,c in enumerate(a):
                    tables[E,mask,j].append(c)
        bad = 0
        for (E,mask,j),v in tables.items():
            a = differences(v)
            if qstart != 3:
                assert a.pop() == 0  # order dq+1 in q
            if j == 0:
                assert a[0] > 0
                stats["charts"] += 1
            for i,c in enumerate(a):
                label = (qstart,n,E,mask,i,j)
                if c < 0:
                    bad += 1
                    if len(firstneg) < 12:
                        firstneg.append((label,c))
                elif c > 0 and (leastpos is None or c < leastpos[0]):
                    leastpos = (c,label)
                stats["positive" if c>0 else "negative" if c<0 else "zero"] += 1
        print("q chart",qstart,"n base",n,"negative coefficients",bad,flush=True)
assert base3_gamma == {1:(7290,29160,6840),2:(7965,28470,6000),
                       3:(32805,75330,12960),4:(4524,19782,4560),
                       5:(26244,64602,11520),6:(30969,74802,13920)}
print("checks",dict(stats),"least positive",leastpos,"first negative",firstneg)
```
