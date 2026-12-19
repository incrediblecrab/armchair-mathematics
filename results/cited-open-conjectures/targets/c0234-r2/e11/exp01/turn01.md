```python
from collections import Counter
from functools import lru_cache

def experiment(s, lengths, exhaustive):
    q = 1 << s
    mask = q - 1
    high = sum(1 << (s*i+s-1) for i in range(128))
    # Both field moduli have lower part t+1: t^2+t+1 or t^3+t+1.
    def times_t(a):
        h = a & high
        return ((a ^ h) << 1) ^ ((h >> (s-1)) * 3)
    def scale(a, c):
        if c < 2:
            return a if c else 0
        b = times_t(a)
        return (a if c & 1 else 0) ^ (b if c & 2 else 0) ^ (times_t(b) if c & 4 else 0)
    inv = [0] + [next(b for b in range(1,q) if scale(a,b) == 1) for a in range(1,q)]
    sqrt = [next(b for b in range(q) if scale(b,b) == a) for a in range(q)]
    def deg(a):
        return (a.bit_length()-1)//s
    def coeff(a,i):
        return (a >> (s*i)) & mask
    def mul(a,b):
        r = 0
        while b:
            r ^= scale(a,b & mask)
            a <<= s
            b >>= s
        return r
    def qr(a,b):
        db = deg(b)
        il = inv[coeff(b,db)]
        u = 0
        while a:
            da = deg(a)
            if da < db:
                break
            j = s*(da-db)
            c = scale(a >> (s*da),il)
            u ^= c << j
            a ^= scale(b,c) << j
        return u,a
    def quotient(a,b):
        u,r = qr(a,b)
        assert not r
        return u
    def gcd(a,b):
        while b:
            a,b = b,qr(a,b)[1]
        return scale(a,inv[coeff(a,deg(a))])
    X = 1 << s
    oddmask = sum(mask << (s*i) for i in range(1,128,2))
    def make_spreader(do_square):
        T = []
        for u in range(q**3):
            v = 0
            for i in range(3):
                c = coeff(u,i)
                v |= (scale(c,c) if do_square else c) << (2*s*i)
            T.append(v)
        def spread(a):
            r = j = 0
            while a:
                r |= T[a & (q**3-1)] << j
                a >>= 3*s
                j += 6*s
            return r
        return spread
    square = make_spreader(True)
    inflate = make_spreader(False)

    @lru_cache(maxsize=32768)
    def factors(f):
        D = deg(f)
        if D <= 1:
            return (f,) if D else ()
        deriv = (f & oddmask) >> s
        if not deriv:
            root = sum(sqrt[coeff(f,2*i)] << (s*i) for i in range(D//2+1))
            return tuple(sorted(factors(root)*2))
        def split(g):
            return tuple(sorted(factors(g) + factors(quotient(f,g))))
        g = gcd(f,deriv)
        if g != 1:
            return split(g)
        h = X
        for d in range(1,D//2+1):
            for _ in range(s):
                h = qr(square(h),f)[1]
            g = gcd(f,h ^ X)
            if g == 1:
                continue
            if g != f:
                return split(g)
            # All factors have degree d. Absolute traces of an F2-basis
            # separate the factors by the Chinese remainder theorem.
            for j in range(1,D):
                for bit in range(s):
                    a = 1 << (s*j+bit)
                    tr = a
                    for _ in range(s*d-1):
                        tr = qr(square(tr),f)[1] ^ a
                    g = gcd(f,tr)
                    if g != 1 and g != f:
                        return split(g)
            raise AssertionError("equal-degree split failed")
        return (f,)

    def divisors(f,m):
        fs = factors(f)
        if any(deg(g)>m for g in fs):
            return []
        ds = [1]
        for g,v in Counter(fs).items():
            old = ds[:]
            power = 1
            for _ in range(v):
                power = mul(power,g)
                ds.extend(mul(b,power) for b in old if deg(b)+deg(power)<=m)
        return sorted(b for b in ds if deg(b)==m)

    def peel(n,M):
        A,B,C,D = M
        rev = []
        for j in range(n,0,-1):
            c = coeff(B,j-1)
            if not c:
                return None,j
            rev.append(c)
            B,D = scale(B,inv[c]),scale(D,inv[c])
            A,B,C,D = B,A ^ (B << s),D,C ^ (D << s)
        if (A,B,C,D) != (1,0,0,1):
            return None,0
        cs = rev[::-1]
        assert cs[-1] == 1
        for c in cs:
            A,B,C,D = (A << s)^B,scale(A,c),(C << s)^D,scale(C,c)
        assert (A,B,C,D) == M and A^D == 1 << (s*n)
        return cs,None

    def graph_check(cs):
        n = len(cs)
        w = [1]
        for c in cs[:-1]:
            w.append(inv[scale(c,w[-1])])
        h = inv[scale(cs[-1],w[-1])]
        steps = w + [scale(v,h if i%2==0 else inv[h]) for i,v in enumerate(w)]
        k = 2*n-4
        L,R = [0]*(k+1),[0]*(k+1)
        edges = []
        for t,v in enumerate(steps):
            assert v
            left = t%2==0
            a = L if left else R
            fixed = R if left else L
            a[0] ^= v
            for i in range(2,k+1):
                a[i] = fixed[i] ^ (scale(R[0],L[i-2]) if i%4 in (2,3) else scale(L[0],R[i-2]))
                if left and i==2:
                    L[1] = L[2]
            edges.append((tuple(L),tuple(R)))
        assert not any(L) and not any(R)
        certificates = []
        for K in (k,k-1):
            if K<2:
                continue
            E = [(l[:K+1],r[:K+1]) for l,r in edges]
            nl,nr = len({l for l,r in E}),len({r for l,r in E})
            assert nl==nr==n and len(set(E))==2*n
            bad = 0
            for j,(l,r) in enumerate(E):
                ll,rr = E[j-1]
                assert (l!=ll and r==rr) if j%2==0 else (l==ll and r!=rr)
                assert l[1]==l[2] and r[1]==0
                for i in range(2,K+1):
                    rhs = scale(r[0],l[i-2]) if i%4 in (2,3) else scale(l[0],r[i-2])
                    bad += (l[i]^r[i]) != rhs
            assert not bad
            certificates.append((K,nl,nr,2*n*(K-1),bad))
        return h,certificates

    def run(n):
        m = n//2
        xm = 1 << (s*m)
        leading = 1 << (s*(m-1))
        pairs = candidates = hits = 0
        rejects = Counter()
        first = None
        for low in range(leading):
            d = leading | low
            a = xm ^ d
            f0 = mul(d,a) << s
            for delta in range(1,q):
                pairs += 1
                f = f0 ^ delta
                for b in divisors(f,m):
                    candidates += 1
                    e = quotient(f,b)
                    M = (inflate(a)<<s,inflate(b),inflate(e),inflate(d)<<s)
                    cs,j = peel(n,M)
                    if cs is None:
                        rejects[j] += 1
                        continue
                    hits += 1
                    if first is None:
                        h,checks = graph_check(cs)
                        first = dict(d=d,delta=delta,b=b,e=e,c=cs,h=h,
                                     checks_K_left_right_residuals_bad=checks)
                    if not exhaustive:
                        break
                if hits and not exhaustive:
                    break
            if hits and not exhaustive:
                break
        assert candidates == hits + sum(rejects.values())
        print(dict(q=q,n=n,pairs=pairs,divisors_tested=candidates,hits=hits,
                   exhaustive=exhaustive or hits==0,rejects_by_j=dict(sorted(rejects.items())),
                   first=first),flush=True)
        return hits
    for n in lengths:
        hits = run(n)
        if q==4:
            assert hits == {11:154,13:286}[n]
    factors.cache_clear()

experiment(2,[11,13],True)
experiment(3,range(3,22,2),False)
```
