```python
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations_with_replacement, permutations
from math import comb, sqrt
from time import monotonic
import numpy as np

start = monotonic()

@cache
def canon(B):
    if not B:
        return ()
    def rep(C):
        cols = sorted(sum(((u >> i) & 1) << j for j,u in enumerate(C))
                      for i in range(max(C).bit_length()))
        cols = [c for c in cols if c]
        return tuple(sum(1 << i for i,c in enumerate(cols) if c & (1 << j))
                     for j in range(len(C)))
    return min(map(rep, permutations(B)))

cases = set()
for d in (5,6,7):
    for m in (2,3):
        for cols in combinations_with_replacement(range(1,1 << m),d):
            B = tuple(sum(1 << i for i,c in enumerate(cols) if c & (1 << j))
                      for j in range(m))
            if min(u.bit_count() for u in B) >= 3 and len(set(B)) == m:
                cases.add(canon(B))
cases = sorted(cases)
assert len(cases) == 256

@cache
def geom(h):
    return tuple((-1)**i * comb(h-i,i) for i in range(h//2+1))

# Each packed polynomial is accompanied by a rigorous coefficient l1 bound.
# Gaussian binomials have nonnegative coefficients and l1 norm binom(n,k).
def engine(bits, packed=False):
    @cache
    def gb(n,k):
        if not 0 <= k <= n: return 0
        if k == 0 or k == n: return 1
        return gb(n-1,k-1) + (gb(n-1,k) << (bits*k))

    @cache
    def data(B):
        m = len(B)
        full = (1 << m)-1
        U = [0]*(full+1)
        for S in range(1,full+1):
            U[S] = U[S&(S-1)] | B[(S&-S).bit_length()-1]
        dim = [u.bit_count() for u in U]

        @cache
        def hist(w,T,K):
            if not K:
                out = {}
                for a in range(w+1):
                    v = {}
                    for S in range(T+1):
                        if S&T != S: continue
                        n,k = w-dim[S],a-dim[S]
                        v[S] = gb(n,k), comb(n,k) if 0 <= k <= n else 0
                    for j in range(m):
                        i = 1 << j
                        if T&i:
                            for S in v:
                                if not S&i:
                                    x,b = v[S]; y,c = v[S|i]
                                    v[S] = x-y,b+c
                    out.update({(a,S):p for S,p in v.items()})
            else:
                i = K&-K; L = K^i
                old = hist(w,T,L)
                out = old.copy()
                for (u,T1),(x,b) in old.items():
                    if not i&T1: continue
                    L1 = L&T1
                    for (a,S),(y,c) in hist(u,T1,L1).items():
                        if not S&i and a-(S&L1).bit_count() == u-L1.bit_count()-1:
                            z,e = out[a,S]
                            out[a,S] = z-x*y,e+b*c
            assert all(x >= 0 for x,b in out.values())
            if packed: assert all(b.bit_length() < bits for x,b in out.values())
            return {k:p for k,p in out.items() if p[0]}

        d = dim[-1]
        cnt,bd = Counter(),Counter()
        for (a,S),(x,b) in hist(d,full,full).items():
            C = canon(tuple(u for j,u in enumerate(B) if S & (1 << j)))
            cnt[a,C] += x; bd[a,C] += b
        hist.cache_clear()
        return d,tuple((a,C,x,bd[a,C]) for (a,C),x in cnt.items())

    @cache
    def F(B,w):
        if w == 0: return (1,),1
        d,H = data(B); s = w-len(B)
        p = [0]*(1+s//2); bound = 0
        for a,C,x,b in H:
            for j in range(min(w-d,w-1-a)+1):
                h = s-a-j+len(C)
                v,e = V(C,a+j,h)
                f = (-1)**(h+1)*x*gb(w-d,j)
                for k,z in enumerate(v): p[k] += (f*z) << (bits*j*(d-a))
                bound += b*comb(w-d,j)*e
        return tuple(p),bound

    @lru_cache(maxsize=600)
    def V(C,u,h):
        assert h >= 0
        p,b = F(C,u); g = geom(h)
        v = [0]*(len(p)+len(g)-1)
        for j,c in enumerate(g):
            for k,z in enumerate(p): v[j+k] += z*c
        return tuple(v),b*sum(map(abs,g))

    def rows(B,r):
        d,H = data(B); b0 = r+len(B)-d; D = (r-1)//2
        A = [[0]*(D+1) for _ in range(r)]; bounds = [0]*r
        for a,C,x,b in H:
            for j in range(r-a+len(C)):
                h = r-a-j+len(C)
                v,e = V(C,a+j,h-1)
                f = (-1)**(h+1)*x
                for k,z in enumerate(v): A[j][k] += (f*z) << (bits*j*(d-a))
                bounds[j] += b*e
        for l in range(r):
            p = [0]*(D+1); bound = 0
            for j in range(l,min(r,l+b0+1)):
                f = gb(b0,j-l); shift = bits*l*(b0-j+l)
                for k,z in enumerate(A[j]): p[k] += (f*z) << shift
                bound += bounds[j]*comb(b0,j-l)
            yield p,bound
    return rows

# Propose affine separators z(q)=(u*q+v)/256 for the positive root
# magnitudes. Neither floating-point roots nor sampled signs certify a row.
ranks = range(7,16)
den = 256
centers = {}
for k in (1,16):
    rows = engine(k)
    for r in ranks:
        roots = []
        for B in cases:
            for p,_ in rows(B,r):
                y = [c << (k*i) for i,c in enumerate(p)]
                f = np.roots([c/max(y) for c in reversed(y)])
                assert max(abs(f.imag)) < 1e-6
                roots.append(np.sort(-f.real))
        f = np.array(roots)
        lo,hi = f.max(axis=0)[:-1],f.min(axis=0)[1:]
        assert np.all((0 < lo) & (lo < hi))
        centers[k,r] = [round(den*sqrt(a*b)) for a,b in zip(lo,hi)]
print("affine proposals ready",round(monotonic()-start,1),flush=True)

bits = 384
base = 1 << bits
rows = engine(bits,True)

def unpack(x,b):
    assert b.bit_length() < bits
    if not x: return []
    sign = 1 if x > 0 else -1
    x = abs(x)
    buf = x.to_bytes(((x.bit_length()+bits-1)//bits)*(bits//8),"little")
    c = []; carry = 0
    for j in range(0,len(buf),bits//8):
        v = int.from_bytes(buf[j:j+bits//8],"little")+carry
        carry = int(v >= base//2)
        c.append(sign*(v-carry*base))
    if carry: c.append(sign)
    while c and not c[-1]: c.pop()
    assert sum(map(abs,c)) <= b
    i = next((i for i,v in enumerate(c) if v),len(c))
    return c[i:]  # remove q^i, harmless for q>=2

def prefix_ok(c,q):
    y = 0
    for v in reversed(c):
        y = q*y+v
        if y < 0: return False
    return y > 0

def eval_at(c,q):
    y = 0
    for v in reversed(c): y = y*q+v
    return y

for r in ranks:
    D = (r-1)//2
    sep = [(u,2*(s-u)) for u,s in zip(centers[16,r],centers[1,r])]
    assert all(0 < u and 0 < 2*u+v for u,v in sep)
    assert all(u < a and 2*u+v < 2*a+b for (u,v),(a,b) in zip(sep,sep[1:]))
    bad = Counter(); first = []; highfail = 0; maxhi = 2; ntests = 0
    for B in cases:
        for l,(p,bound) in enumerate(rows(B,r)):
            tests = [(p[0],bound),(p[-1],bound)]
            for j,(u,v) in enumerate(sep,1):
                y = p[-1]; power = den
                for a in p[-2::-1]:
                    y = a*power-((u*y) << bits)-v*y
                    power *= den
                tests.append(((-1)**j*y,bound*max(den,abs(u)+abs(v))**D))
            for j,(x,b) in enumerate(tests):
                ntests += 1
                c = unpack(x,b)
                if not c or c[-1] <= 0:
                    highfail += 1
                    if len(first)<3: first.append((B,l,j,"leading"))
                    continue
                hi = 2
                while not prefix_ok(c,hi): hi *= 2
                maxhi = max(maxhi,hi)
                for q in range(2,hi):
                    if eval_at(c,q) <= 0:
                        bad[q] += 1
                        if len(first)<3: first.append((B,l,j,q))
    print("r",r,"exact sign polynomials",ntests,"z=(u*q+v)/256",sep,
          "uniform real-q threshold",maxhi,"wrong leading signs",highfail,
          "integer q with failed signs",dict(sorted(bad.items())),
          "first misses",first,"elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start > 215: break
```
