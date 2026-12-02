```python
from itertools import product, combinations_with_replacement
from functools import cache
from collections import Counter
from math import comb, gcd
from time import monotonic

# Complete the rank-5 through rank-24 grid, including all positive branch
# dimensions for each field assignment. All sign certifications use integers.
R = 24
start = monotonic()

@cache
def gb(n, j, q):
    if j == 0 or j == n:
        return 1
    return gb(n-1, j-1, q) + q**j * gb(n-1, j, q)

def gamma(h):
    L = len(h)-1
    f = list(h[:L//2+1])
    for j in range(len(f)):
        for i in range(j+1, len(f)):
            f[i] -= f[j]*comb(L-2*j, i-j)
    while len(f) > 1 and not f[-1]:
        f.pop()
    return f

def variations(signs):
    s = [v > 0 for v in signs if v]
    return sum(i != j for i, j in zip(s, s[1:]))

def shorten(a, e, prec):
    # Some positive multiple of the exact polynomial has coefficient i
    # in [a[i]-e,a[i]+e]. Drop bits only with an outward error bound.
    shift = max(map(int.bit_length, a), default=0)-prec
    if shift <= 0:
        return a, e
    return [v >> shift for v in a], 1+((e+(1 << shift)-1) >> shift)

def certified_sturm(p, prec):
    a, ea = shorten(p, 0, prec)
    b, eb = shorten([i*p[i] for i in range(1, len(p))], 0, prec)
    sm, sz = [], []
    while True:
        if abs(a[-1]) <= ea or abs(a[0]) <= ea:
            return None
        sm.append(a[-1]*(-1)**(len(a)-1))
        sz.append(a[0])
        if len(a) == 1:
            return variations(sm), variations(sz)
        if not b or abs(b[-1]) <= eb:
            return None
        v, mb = b[-1], max(map(abs, b))
        s = 1 if v > 0 else -1
        while len(a) >= len(b):
            d = len(a)-len(b)
            u = a[-1]
            err = (abs(v)+mb+2*eb)*ea + (abs(u)+max(map(abs, a)))*eb
            a = [z*abs(v) for z in a]
            for i, z in enumerate(b):
                a[i+d] -= s*u*z
            # Leading coefficient is identically zero by construction.
            a.pop()
            a, ea = shorten(a, err, prec)
        a, ea, b, eb = b, eb, [-z for z in a], ea

method = Counter()
def sturm(g):
    g = list(g)
    zero = 0
    while not g[0]:
        zero += 1
        del g[0]
    d = len(g)-1
    if d == 0:
        return zero, 0, 0, 0, 0
    # Rescale z by a positive power of two (or its inverse).
    s = (abs(g[0]).bit_length()-abs(g[-1]).bit_length())//d
    p = [v << (s*i-min(0, s*d)) for i, v in enumerate(g)]
    for prec in (128, 320, 768):
        v = certified_sturm(p, prec)
        if v is not None:
            method[prec] += 1
            return zero, 0, d, *v
    # Includes the case of an actual nonconstant derivative gcd.
    from sympy import Poly, QQ, symbols
    z = symbols("z")
    P = Poly.from_list(g[::-1], z, domain=QQ)
    Q = P.sqf_part()
    seq = Q.sturm()
    method["rational"] += 1
    return (zero, d-Q.degree(), Q.degree(),
            variations([f.LC()*(-1)**f.degree() for f in seq]),
            variations([f.TC() for f in seq]))

assert sturm([4,4,1]) == (0,1,1,1,0)
assert sturm([1,0,1]) == (0,0,2,1,1)
method.clear()

def axpy(dst, w, src):
    for i, v in enumerate(src):
        dst[i] += w*v

def recover(P):
    r = len(P)-1
    # (1-x)H = rev_r(P) - P, including the contribution from the top.
    acc = 0
    h = []
    for i in range((r+1)//2):
        acc += P[r-i]-P[i]
        h.append(acc)
    return h+h[:r//2][::-1]

@cache
def row(n, q, k):
    return tuple((-q**k)**(n-j)*gb(n, j, q) for j in range(n))

def parameters(max_sum, m):
    if m == 0:
        yield ()
    else:
        for i in range(max_sum+1):
            for tail in parameters(max_sum-i, m-1):
                yield (i,)+tail

counts = Counter()
profiles = Counter()
hit = None
witness = None
rank5min = {}
rank5changes = Counter()
unit = Counter()
extreme = None

def field_batch(qs):
    global hit, witness, extreme
    m = len(qs)
    maxk = 3 if len(set(qs)) == 1 and qs[0] in (2,3,4) else 1
    T = {}
    local = 0
    for k in range(maxk+1):
        for a in parameters(R-k, m):
            r = k+sum(a)
            if r == 0:
                T[k,a] = ([1],)*(m+1)
                continue
            # D_i contains the strict j<a_i terms of the i-th one-dimensional
            # Gaussian transform applied after transforms 0,...,i-1.
            D = []
            P = [0]*(r+1)
            for i, (n,q) in enumerate(zip(a,qs)):
                di = [0]*r
                for j, w in enumerate(row(n,q,k)):
                    axpy(di, w, T[k,a[:i]+(j,)+a[i+1:]][i])
                axpy(P, 1, di)
                D.append(di)
            for u in range(k):
                w = (-1)**(k-u)*gb(k,u,qs[0])
                axpy(P, w, T[u,a][-1])
            h = recover(P)
            assert h[0] > 0
            partial = [h]
            for di in D:
                partial.append([v+w for v,w in zip(partial[-1],di)])
            T[k,a] = partial
            if (not k or r < 5 or min(a) == 0 or
                any(qs[i] == qs[i+1] and a[i] > a[i+1] for i in range(m-1))):
                continue

            # Remove exactly the nonzero core flats from the first convolution.
            for u in range(k):
                axpy(P, -(-1)**(k-u)*gb(k,u,qs[0]), T[u,a][0])
            deleted = recover(P)
            key = (r,k,m,qs,a)
            if key == (5,1,2,(2,256),(3,1)):
                assert deleted == [16376,173082,347252,173082,16376]
                assert h == [16384,173148,347368,173148,16384]
            ratios = []
            for name, H in (("deleted",deleted),("control",h)):
                G = gamma(H)
                cert = sturm(G)
                zero, gd, deg, vm, vz = cert
                counts[r,m,name] += 1
                profiles[r,name,cert] += 1
                if vm-vz != deg:
                    rec = (key,name,tuple(H),tuple(G),cert)
                    if hit is None or rec[:2] < hit[:2]:
                        hit = rec
                        print("DEFICIT", rec, flush=True)
                if r == 5:
                    A,B,C = G
                    num,den = B*B,4*A*C
                    ratios.append((num,den))
                    best = rank5min.get(name)
                    if best is None or num*best[1] < best[0]*den:
                        t = gcd(num,den)
                        rank5min[name]=(num//t,den//t,key,tuple(G))
                if key == (11,1,3,(2,16,256),(5,3,2)) and name == "deleted":
                    witness = (key,tuple(G),cert,sturm(H))
                if name == "deleted" and r == 24:
                    # Smallest local Newton ratio relative to the sharp
                    # binomial coefficient bound. Not a root-count proxy.
                    for j in range(1,deg):
                        n = G[j]**2*j*(deg-j)
                        d = G[j-1]*G[j+1]*(j+1)*(deg-j+1)
                        if extreme is None or n*extreme[1] < d*extreme[0]:
                            t = gcd(n,d)
                            extreme = (n//t,d//t,key,j)
            if ratios:
                (n,d),(N,Dn) = ratios
                rank5changes[(n*Dn>N*d)-(n*Dn<N*d)] += 1
            local += 1
    return local

for m in (2,3):
    fields = sorted(set(combinations_with_replacement((2,4,16,256),m))|{(3,)*m})
    for qs in fields:
        n = field_batch(qs)
        print("batch",qs,"parameter tuples",n,"elapsed",round(monotonic()-start,1),
              "non-full profiles",
              [(r,name,cs) for r,name,cs in profiles
               if cs != (0,0,(r-1)//2,(r-1)//2,0)][:4], flush=True)

print("rank, counts for two and three branches (paired controls for every tuple)")
for r in range(5,R+1):
    print(r,counts[r,2,"deleted"],counts[r,3,"deleted"])
print("total deleted",sum(v for (r,m,n),v in counts.items() if n=="deleted"))
print("Sturm methods incl. direct H check",dict(method))
print("rank 5 ratios",rank5min,dict(rank5changes))
print("mixed witness",witness)
print("rank 24 minimum normalized Newton ratio, tuple, index",extreme)
print("smallest deficit",hit)
```
