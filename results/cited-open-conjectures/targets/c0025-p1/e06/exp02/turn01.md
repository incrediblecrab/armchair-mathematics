```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, prod

def parts(n, lo=1):
    if not n:
        yield ()
    for j in range(lo, n + 1):
        for rest in parts(n-j, j):
            yield (j,) + rest

def table(cols):
    t = [0]
    for c in cols:
        t += [v ^ c for v in t]
    return t

def parity(v):
    return v.bit_count() & 1

def dot(v, w):
    return parity(v & w)

def sp(d):
    m = d // 2
    return 2**(m*m) * prod(4**i-1 for i in range(1, m+1))

def orth(d, sign):
    if not d:
        return 1
    m = d // 2
    return 2 * 2**(m*(m-1)) * (2**m-sign) * prod(4**i-1 for i in range(1,m))

def zpart(p):
    return prod(a**k * factorial(k) for a,k in Counter(p).items())

def odd_primary(p):
    key, c = [], 1
    for r in range(3, max(p)+1, 2):
        lam = tuple(sorted(j & -j for j in p if j % r == 0))
        if not lam:
            continue
        key.append((r, lam))
        doubles = [1]
        while (v := 2*doubles[-1] % r) != 1:
            doubles.append(v)
        selfrec = r-1 in doubles
        f = len(doubles)
        q = 2**(f//2 if selfrec else f)
        from math import gcd
        packets = sum(gcd(a,r)==1 for a in range(r)) // (f if selfrec else 2*f)
        dimend = sum(min(a,b) for a in lam for b in lam)
        m = Counter(lam)
        u = q**(dimend - sum(h*(h+1)//2 for h in m.values()))
        for h in m.values():
            for i in range(1,h+1):
                u *= q**i - ((-1)**i if selfrec else 1)
        c *= u**packets
    return tuple(key), c

# Wall form on im(N), N=g-I: beta(Nx,Ny)=B(x,Ny).
# Store beta and the restriction T=N|im(N) in the same basis.
class Wall:
    def __init__(self, rows, Tcols):
        self.r = r = len(rows)
        self.T = T = table(Tcols)
        cols = [sum(((v>>i)&1)<<j for j,v in enumerate(rows)) for i in range(r)]
        self.L, self.R = table(rows), table(cols)
        self.linear = not any(Tcols)
        if self.linear:
            self.alt = not any((v>>i)&1 for i,v in enumerate(rows))
            self.key = (r, "sym", self.alt)
            return
        self.ch = []
        self.labels = []
        groups = defaultdict(list)
        for v in range(1<<r):
            x, ch, sig = v, [], 0
            while x:
                sig |= dot(self.L[x], v) << len(ch)
                ch.append(x)
                x = T[x]
            self.ch.append(ch)
            lab = (len(ch), sig)
            self.labels.append(lab)
            groups[lab].append(v)
        self.key = (r, tuple(sorted((k,len(v)) for k,v in groups.items())))
        self.pools = {k:sum(1<<v for v in vs) for k,vs in groups.items()}
        # Longest Jordan chains first. Independent bottoms certify a direct sum.
        bottoms = {0}
        self.base = []
        for v in sorted(range(1,1<<r),
                        key=lambda v:(-len(self.ch[v]),len(groups[self.labels[v]]),v)):
            b = self.ch[v][-1]
            if b not in bottoms:
                self.base.append(v)
                bottoms |= {x^b for x in bottoms}
        assert sum(len(self.ch[v]) for v in self.base) == r
        allbits = (1 << (1<<r))-1
        self.digits = [allbits // ((1<<(1<<i))+1) << (1<<i) for i in range(r)]
        self.halves = {0:0}

    def half(self, cov):
        if cov not in self.halves:
            b = cov & -cov
            self.halves[cov] = self.half(cov^b) ^ self.digits[b.bit_length()-1]
        return self.halves[cov]

def wall_iso(A, D, count=False):
    if A.key != D.key:
        return 0
    if A.linear:
        if not count:
            return 1
        r = A.r
        if A.alt:
            return sp(r)
        return sp(r-1) if r%2 else 2**(r-1)*sp(r-2)

    base = A.base
    k = len(base)
    pools = [D.pools[A.labels[v]] for v in base]

    @lru_cache(None)
    def cross(i,v,j):
        mask = pools[j]
        for x,y in zip(A.ch[base[i]], D.ch[v]):
            for cov,bit in ((D.L[y], dot(A.L[x],base[j])),
                            (D.R[y], dot(A.R[x],base[j]))):
                h = D.half(cov)
                mask &= h if bit else ~h
        return mask

    def extend(i, masks):
        if i == k:
            return True
        options = masks[0]
        if i+1 == k:
            return bool(options)
        while options:
            t = options & -options
            options ^= t
            v = t.bit_length()-1
            rest = [m & cross(i,v,j) for j,m in enumerate(masks[1:],i+1)]
            if all(rest) and extend(i+1,rest):
                return True
        return False

    if not count:
        ans = int(extend(0,pools))
    else:
        # Orbit-stabilizer on the ordered module generators. Count only
        # images which extend to a full beta-isometry fixing the prefix.
        assert A is D
        ans, masks = 1, pools
        for i in range(k):
            options, size = masks[0], 0
            while options:
                t = options & -options
                options ^= t
                v = t.bit_length()-1
                rest = [m & cross(i,v,j) for j,m in enumerate(masks[1:],i+1)]
                if all(rest) and extend(i+1,rest):
                    size += 1
            assert size
            ans *= size
            masks = [m & cross(i,base[i],j) for j,m in enumerate(masks[1:],i+1)]
    cross.cache_clear()
    return ans

@lru_cache(None)
def unipotent(blocks):
    # A cycle of length u*b (u a 2-power, b odd) contributes, on the
    # 1-primary part, a u-cycle with each coordinate repeated b times.
    k = sum(u for u,b in blocks)
    d = k-2
    mask, ones = (1<<d)-1, (1<<k)-1
    def lift(x):
        return x | (parity(x)<<d)
    def project(x):
        return (x ^ (ones if x>>(k-1) else 0)) & mask
    def N(x):
        a = lift(x)
        pos, h = 0, 0
        for u,b in blocks:
            m = (1<<u)-1
            z = (a>>pos)&m
            h |= (((z<<1)&m) | (z>>(u-1)))<<pos
            pos += u
        return x ^ project(h)
    def Q(x):
        a, pos, s = lift(x), 0, 0
        for u,b in blocks:
            s += b * ((a>>pos)&((1<<u)-1)).bit_count()
            pos += u
        return (s//2)&1
    def B(x,y):
        return dot(lift(x),lift(y))

    vs = range(1<<d)
    Qs = list(map(Q,vs))
    sign = 1 if Qs.count(0)*2 > len(Qs) else -1
    order = orth(d,sign)
    known = {0:0}
    ws, lifts = [], []
    for i in range(d):
        w = N(1<<i)
        if w not in known:
            b = 1<<len(ws)
            known.update({v^w:t^b for v,t in known.items()})
            ws.append(w)
            lifts.append(1<<i)
    rows = [sum(B(x,w)<<j for j,w in enumerate(ws)) for x in lifts]
    wall = Wall(rows,[known[N(w)] for w in ws])
    # By ordinary Witt extension, the pointwise stabilizer of im(N)
    # has order |O| divided by the number of ordered isometric embeddings.
    eligible = list(vs)
    span, embeddings = {0}, 1
    for i,w in enumerate(ws):
        ways = sum(x not in span and Qs[x]==Qs[w] and
                   all(B(x^w,h)==0 for h in ws[:i]) for x in eligible)
        embeddings *= ways
        span |= {x^w for x in span}
    assert order % embeddings == 0
    return (d,sign,wall.key), wall, order//embeddings

def experiment(n):
    fibers = defaultdict(list)
    classes, total = [], 0
    for p in parts(n):
        if (n-len(p))%2:
            continue
        total += 1
        prim, cp = odd_primary(p)
        blocks = tuple(sorted((j&-j,(j//(j&-j))%4) for j in p))
        uk, w, kernel = unipotent(blocks)
        bucket = fibers[(prim,uk)]
        for idx in bucket:
            old, c, ps = classes[idx]
            if wall_iso(w,old):
                ps.append(p)
                break
        else:
            c = cp * kernel * wall_iso(w,w,True)
            idx = len(classes)
            classes.append((w,c,[p]))
            bucket.append(idx)
        assert c % zpart(p) == 0, (n,p,c,zpart(p))
    covered = F()
    for i,(_,c,ps) in enumerate(classes):
        fix = sum(F(c,zpart(p)) for p in ps)
        assert fix.denominator == 1, (n,ps,c,fix)
        covered += F(2,c)
        print(n,i+1,"C_O",c,"types"," / ".join(".".join(map(str,p)) for p in ps))
    delta = 1-covered
    print("RESULT", n, "even types",total,"O-classes",len(classes),
          "covered",covered,"delta",delta,"gap",delta-F(89,325),flush=True)

for n in (12,16):
    experiment(n)
```
