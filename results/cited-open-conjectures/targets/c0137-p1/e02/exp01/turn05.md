```python
import itertools
import math
from collections import Counter, defaultdict
from functools import lru_cache
import sympy as s

# Extend the uniform small-factor search to trace degree 10.
# At three quadratic traces, enumerate all possible residues of H, not
# just their norms. Together with four rational traces this gives a
# modulus of degree 10, so each residue has at most three candidate lifts.
D = 10
t = s.Symbol("t")
def poly(v):
    return s.Poly.from_list(v[::-1], t, domain=s.QQ)

one, X = poly([1]), poly([0, 1])

def times(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, z in enumerate(a):
        for j, w in enumerate(b):
            out[i+j] += z*w
    return tuple(out)

def rem(a, m):
    a = list(a)
    d = len(m)-1
    while len(a) > d:
        c = a.pop()
        i = len(a)-d
        for j in range(d):
            a[i+j] -= c*m[j]
    return tuple(a + [0]*(d-len(a)))

def real_cyclo(k):
    f = s.cyclotomic_poly(k, t, polys=True)
    d = f.degree()//2
    h, a, b = int(f.nth(d))*one, 2*one, X
    for j in range(1, d+1):
        h += int(f.nth(d+j))*b
        a, b = b, X*b-a
    return h

def screen(k):
    C = real_cyclo(k)
    L = [2*one, X.rem(C)]
    for j in range(2, 2*k):
        L.append((X*L[-1]-L[-2]).rem(C))
    u, v = (X+one).invert(C), (X*X-X-one).invert(C)
    N = {}
    for r in range(1, k):
        if (r-1) % math.gcd(k, 6) or math.gcd(r*(2*r-1), k) != 1:
            continue
        T = ((L[2*r-1]+one)*u + (L[r]**2-L[r]-one)*v).rem(C)
        n = abs(C.resultant(T))
        assert n and n.q == 1
        N[r] = int(n)
    return C, N

# If H divides T, every trace root of H has absolute value <5/2:
# the reciprocal S has leading coefficient 2 and height 2, so every
# x-root satisfies 1/2 < |x| < 2. Also LC(H) is 1 or 2.
bound = [2*math.comb(D,i)*5**(D-i)//2**(D-i) for i in range(D+1)]
def remainder_bounds(M):
    rows = [rem((0,)*j+(1,), M) for j in range(D+1)]
    return [sum(bound[j]*abs(rows[j][i]) for j in range(D+1))
            for i in range(len(M)-1)]

def quadratic_residues(C, norms, unit0):
    b, a = int(C.nth(0)), int(C.nth(1))  # tau^2 = -a*tau-b
    def mul(z, w):
        u, v = z
        m, n = w
        return u*m-b*v*n, u*n+v*m-a*v*n
    def norm(u, v):
        return u*u-a*u*v+b*v*v
    E = (unit0, 1)
    en = norm(*E)
    assert abs(en) == 1
    Einv = ((unit0-a)*en, -en)
    assert mul(E, Einv) == (1, 0)
    N = max(norms)
    B = 2*5**D
    K = 2*B.bit_length()+4
    residues = set()
    # Both embeddings of w=H(tau) have magnitude < B, hence >1/B
    # when its nonzero integral norm divides a screen norm. The selected
    # unit has 3/2 < E < 4 at the positive root: some |j| <= K makes
    # 1 <= |w E^j| < 4. Its conjugate then has magnitude <= N.
    # Since the two roots differ by >2 and |tau|<2, the normalized
    # integer coefficients have |v|<=(N+4)/2 and |u|<=N+8.
    for u in range(-N-8, N+9):
        for v in range(-(N+4)//2, (N+4)//2+1):
            n = abs(norm(u, v))
            if not n or not any(z % n == 0 for z in norms):
                continue
            for step in (E, Einv):
                w = (u, v)
                for _ in range(K+1):
                    if max(map(abs,w)) <= 3*B:
                        residues.add(w)
                    w = mul(w, step)
    return residues

M = (0, 4, -4, -1, 1)  # (t+2)t(t-1)(t-2)
parts = []
for m2, z, p1, p2 in itertools.product((-2,-1,1,2), repeat=4):
    v, r = divmod(m2+p2-2*z, 8)
    if r:
        continue
    w, r = divmod(p2-m2-4*(p1-z-v), 12)
    if not r:
        parts.append((z, p1-z-v-w, v, w))
assert len(parts) == 12

extra = []
for k in (7,9,14,18,15,16,20,24,21,28,30,36,11,13,17,19,23,25,27,32):
    C, norms = screen(k)
    extra.append((k, C, norms, set(norms.values())))

counts = Counter()
hits = []
@lru_cache(maxsize=16384)
def forced_param(v):
    if v in (1,2):
        return 0
    q = v if v%2 else v//2
    return q if q > 997 and s.isprime(q) and s.isprime(2*q-1) else -1

def check(h):
    while h and not h[-1]:
        h = h[:-1]
    d = len(h)-1
    if not 1 <= d <= D or h[-1] not in (1,2) or math.gcd(*h) != 1:
        return
    q = forced_param(abs(sum(c*(-1)**j for j,c in enumerate(h))))
    if q < 0:
        return
    # Newton sums for A*tau, whose monic polynomial has coefficients c_i.
    A = h[-1]
    c = [A**(i-1)*h[-1-i] for i in range(1,d+1)]
    ps = []
    for i in range(1,d+1):
        z = -i*c[i-1]-sum(c[j-1]*ps[i-j-1] for j in range(1,i))
        if abs(z)*2**i > d*(5*A)**i:
            return
        ps.append(z)
    counts["after interpolation, evaluations and Newton bounds"] += 1
    H = poly(list(h))
    for k,C,by_r,ns in extra:
        n = abs(int(C.resultant(H.rem(C))))
        if not n or (by_r[q%k] % n if q else not any(z%n == 0 for z in ns)):
            return
    hits.append((h,q))

for k, unit0 in ((12,2), (8,1), (5,1)):
    C, N = screen(k)
    b, a = int(C.nth(0)), int(C.nth(1))
    mod = (b,a,1)
    vals = quadratic_residues(C, set(N.values()), unit0)
    m0,m1 = rem(M, mod)
    det = m0*m0-a*m0*m1+b*m1*m1
    assert det
    def adj(u,v):
        return (m0-a*m1)*u+b*m1*v, m0*v-m1*u
    groups = defaultdict(list)
    for u,v in vals:
        n0,n1 = adj(u,v)
        groups[n0%det,n1%det].append((n0,n1))
    MM = times(M,mod)
    rb = remainder_bounds(MM)
    new = []
    for R in parts:
        r0,r1 = adj(*rem(R,mod))
        for n0,n1 in groups[r0%det,r1%det]:
            z1 = (n1-r1)//det
            if abs(z1) > rb[-1]:
                continue
            z0 = (n0-r0)//det
            if abs(z0+M[-2]*z1) > rb[-2]:
                continue
            W = tuple(c+z0*u+z1*v for c,u,v in
                      zip(R+(0,0), M+(0,), (0,)+M))
            if any(abs(c)>lim for c,lim in zip(W,rb)):
                continue
            if len(MM)-1 == D:
                counts["degree-10 modulus residues"] += 1
                check(W)
                for lc in (1,2):
                    check(tuple(c+lc*w for c,w in zip(W+(0,),MM)))
            else:
                new.append(W)
    print("order",k,"possible norms of T",sorted(set(N.values())),
          "quadratic residues",len(vals),"CRT modulus degree",len(MM)-1,
          "retained",counts["degree-10 modulus residues"] if len(MM)-1==D else len(new),
          flush=True)
    parts, M = new, MM

print("counts",dict(counts))
print("survivors (H ascending, forced q or 0)",hits)
```
