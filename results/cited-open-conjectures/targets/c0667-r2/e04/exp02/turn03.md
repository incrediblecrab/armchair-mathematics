```python
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import isqrt

# Self-contained: enumerate the halves and test the joins in the same run.
BASE = 1 << 32
S = 1 << 80
D = 1 << 40
orders = (22, 23, 24)

def sqpoly(M, h):
    # chi(x) = x^(h mod 2) P(x^2); M packs the matching counts.
    return tuple((-1)**j * ((M >> (32*j)) % BASE) for j in range(h//2+1))

def shifted(P, a, b):
    # Coefficients of b^deg(P) P((X+a)/b), constant first.
    q = [c*b**j for j,c in enumerate(P)]
    while q:
        for j in range(1,len(q)):
            q[j] += a*q[j-1]
        yield q.pop()

def compare(P, a, b=1):
    it = shifted(P,a,b)
    c = next(it)
    if c < 0 or any(z < 0 for z in it):
        return 1
    return 0 if c == 0 else -1

def band_end(P, m, n, side):
    scale = 1 << 32
    while True:
        t = isqrt(m*scale*scale)
        u = t + (t*t != m*scale*scale)
        off = side*(scale >> (n-12))
        lo = compare(P,(t+off)**2,scale**2)
        if t == u or lo == compare(P,(u+off)**2,scale**2):
            return lo
        scale <<= 16

sizes, Ms, Fs, codes = [], [], [], []

def branches(total,end):
    if not total:
        yield ()
    else:
        for i in range(bisect_right(sizes,total,0,end)):
            for rest in branches(total-sizes[i],i+1):
                yield (i,)+rest

def at_root(ids):
    M = F = 1
    for i in ids:
        M,F = M*Ms[i]+BASE*F*Fs[i], F*Ms[i]
    return M,F

def root_code(ids):
    return '('+''.join(codes[i] for i in ids)+')'

for h in range(1,10):
    batch = list(branches(h-1,len(sizes)))
    for ids in batch:
        M,F = at_root(ids)
        sizes.append(h)
        Ms.append(M)
        Fs.append(F)
        codes.append(root_code(ids))

def free_trees(h):
    for ids in branches(h-1,bisect_right(sizes,(h-1)//2)):
        yield at_root(ids)[0],ids,None
    if h%2 == 0:
        start,end = bisect_right(sizes,h//2-1),bisect_right(sizes,h//2)
        for i in range(start,end):
            for j in range(i,end):
                yield Ms[i]*Ms[j]+BASE*Fs[i]*Fs[j],i,j

hits = defaultdict(list)
totals = []
for h in range(6,19):
    bands = [(m,[n for n in orders if m+1 <= h <= n-m-1])
             for m in range(5,12)]
    bands = [(m,ns) for m,ns in bands if ns]

    @lru_cache(None)
    def classify(M):
        P = sqpoly(M,h)
        out = []
        for m,ns in bands:
            side = compare(P,m)
            if side and side*compare(P,128*m+side,128) >= 0:
                continue
            for n in ns:
                if not side or side*band_end(P,m,n,side) < 0:
                    out.append((n,m,side))
        return out

    count = 0
    for M,L,R in free_trees(h):
        count += 1
        keys = classify(M)
        if keys:
            code = root_code(L) if R is None else codes[L][:-1]+codes[R]+')'
            for key in keys:
                hits[key].append(code)
    totals.append(count)
    classify.cache_clear()

assert totals == [6,11,23,47,106,235,551,1301,3159,7741,19320,48629,123867]
control = '('+('('+'()'*3+')')*2+')'
assert all(control in hits[n,5,0] for n in orders)
print("Free trees, h=6..18:",totals,"; sqrt(5) depth-two control present",flush=True)

def interval(P,l,u):
    lo = hi = P[0]
    den = 1
    for c in P[1:]:
        den *= S
        lo = lo*(l if lo >= 0 else u)+c*den
        hi = hi*(u if hi >= 0 else l)+c*den
    return Fraction(lo,den),Fraction(hi,den)

@lru_cache(None)
def half(code,m):
    adj,stack = [],[]
    for c in code:
        if c == '(':
            v = len(adj)
            adj.append([])
            if stack:
                adj[v].append(stack[-1])
                adj[stack[-1]].append(v)
            stack.append(v)
        else:
            stack.pop()
    assert not stack
    h = len(adj)
    masks = [sum(1<<w for w in ns) for ns in adj]
    full = (1<<h)-1

    @lru_cache(None)
    def matching(mask):
        if not mask:
            return 1
        v = mask & -mask
        rem = mask ^ v
        ns = masks[v.bit_length()-1] & rem
        acc = matching(rem)
        while ns:
            w = ns & -ns
            acc += BASE*matching(rem ^ w)
            ns ^= w
        return acc

    def rooted(v,p):
        return '('+''.join(sorted(rooted(w,v) for w in adj[v] if w != p))+')'

    orbits = defaultdict(list)
    for v in range(h):
        orbits[rooted(v,-1)].append(v)

    M = matching(full)
    P = sqpoly(M,h)
    if compare(P,m) == 0:
        l = u = m*S
    else:
        l,u = (m-1)*S,(m+1)*S
        assert compare(P,l,S) > 0 and compare(P,u,S) < 0
        while u-l > 1:
            t = (l+u)//2
            c = compare(P,t,S)
            if c > 0:
                l = t
            elif c < 0:
                u = t
            else:
                l = u = t

    # At y=r^2, z_a^2 = P_(H-a)(y)/(2 y^(h mod 2) P'_H(y)).
    d = len(P)-1
    den = [2*(d-i)*P[i] for i in range(d)]+[0]*(h%2)
    dl,du = interval(den,l,u)
    assert dl > 0
    reps = []
    norml = normu = 0
    for vs in orbits.values():
        a = vs[0]
        F = matching(full ^ (1<<a))
        ql,qu = interval(sqpoly(F,h-1),l,u)
        assert ql > 0
        zl,zu = ql/du,qu/dl
        reps.append((a,F,zl,zu))
        norml += len(vs)*zl
        normu += len(vs)*zu
    assert norml <= 1 <= normu
    matching.cache_clear()
    return M,reps

def above(P,t):
    # Descartes is exact with multiplicity for a real-rooted polynomial.
    signs = [z > 0 for z in shifted(P,t*t,D*D) if z]
    return sum(a != b for a,b in zip(signs,signs[1:]))

@lru_cache(None)
def gapbox(M,n):
    P = sqpoly(M,n)
    assert above(P,0) >= 2 and above(P,5*D) == 0
    def bracket(k):
        lo,hi = 0,5*D
        while hi-lo > 1:
            mid = (lo+hi)//2
            if above(P,mid) >= k:
                lo = mid
            else:
                hi = mid
        return lo,hi
    a,b = bracket(1)
    c,d = bracket(2)
    return a-d,b-c,(a,b),(c,d)

def comet(n,k):
    star = 1+k*BASE
    M,F = star,1
    for _ in range(n-2*k-2):
        M,F = M+BASE*F,M
    return M*star+BASE*F

def sqrt_scaled_floor(x):
    return isqrt(x.numerator*D*D//x.denominator)

print("n m | below equal above | pairs_eq pairs_above | orbit_joins product_discards survivors | all_joins_gap>U")
for n in orders:
    U = Fraction(1,1<<(n-12))
    prodlo = produp = min_gl = min_gu = None
    small = []
    for m in range(5,n//2):
        bands = [hits[n,m,s] for s in (-1,0,1)]
        pairs = [0,0]
        joins = discards = losses = 0
        for A in bands[0]:
            for side,Bs in enumerate(bands[1:]):
                for B in Bs:
                    if len(A)+len(B) != 2*n:
                        continue
                    pairs[side] += 1
                    MA,ra = half(A,m)
                    MB,rb = half(B,m)
                    for a,FA,al,au in ra:
                        for b,FB,bl,bu in rb:
                            joins += 1
                            pl,pu = al*bl,au*bu
                            prodlo = pl if prodlo is None else min(prodlo,pl)
                            produp = pu if produp is None else min(produp,pu)
                            discards += (pl >= U*U)
                            # Audit even the compression discards by exact inertia.
                            MJ = MA*MB+BASE*FA*FB
                            gl,gu,rbox,bbox = gapbox(MJ,n)
                            obj = (m,A,a,B,b)
                            min_gl = gl if min_gl is None else min(gl,min_gl)
                            if min_gu is None or gu < min_gu:
                                min_gu = gu
                                witness = (obj,rbox,bbox,sqpoly(MJ,n))
                            if gl >= D*U:
                                losses += 1
                            else:
                                small.append((gl,gu,obj))
        print(n,m,"|",*(len(ss) for ss in bands),"|",*pairs,"|",
              joins,discards,joins-discards,"|",losses,flush=True)
    print("order",n,"D=2^40; D*U =",int(D*U),
          "; min coordinate product times D enclosed in",
          (sqrt_scaled_floor(prodlo),sqrt_scaled_floor(produp)+1))
    print("strict enclosure of minimum joined gap times D:",(min_gl,min_gu),
          "; upper-bound witness (object, R box, beta box, squared polynomial):",witness)
    print("C(5,n-10) gap times D:",gapbox(comet(n,5),n)[:2],"; unresolved:",small[:5])
    if small:
        print("all same-order comet gap boxes:",
              [(k,gapbox(comet(n,k),n)[:2]) for k in range((n-2)//2+1)])
print("Object=(m,lower-half code,attachment,upper-half code,attachment). "
      "Each '(' opens a new child in preorder, ')' closes it; vertices numbered from 0 in each half.")
```
