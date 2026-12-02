```python
from itertools import product
from functools import cache
from collections import Counter
from math import factorial
import sympy as sp

z, y = sp.symbols("z y")  # y = m-1
stable = [s for s in range(128) if not (s & (s << 1))]

@cache
def flag_basis(q):
    @cache
    def gauss(a, b):
        if b == 0 or a == b:
            return 1
        return gauss(a-1, b-1) + q**b * gauss(a-1, b)

    def restricted(m, mask):
        # One possible projected point and one possible projected line;
        # mask specifies which intermediate projected dimensions are allowed.
        dims = [0] + [d for d in (1, 2) if mask & (1 << (d-1))] + [3]
        flags = {}
        for u, a, d in sorted(product(range(3), range(5), dims), key=sum):
            r = u+a+d
            f = [0] * (1 << max(0, r-1))
            f[0] = 1
            for (v, b, e), h in flags.items():
                k = v+b+e
                if k == 0 or v > u or b > a or e > d:
                    continue
                count = gauss(a, b) * q**((a-b)*e)
                if (u, v) == (2, 1):
                    count *= m+1
                offset = 1 << (k-1)
                for i, t in enumerate(h):
                    f[offset+i] += count*t
            flags[u, a, d] = f
        h = flags[2, 4, 3][:]
        for j in range(8):
            bit = 1 << j
            for s in range(256):
                if s & bit:
                    h[s] -= h[s ^ bit]
        return tuple(sum(h[255 ^ s] for s in stable if s.bit_count() == k)
                     for k in range(5))

    ans = []
    for m in (1, 2):
        v = [restricted(m, b) for b in range(4)]
        # Separate flags using neither, only point, only line, or both.
        ans.append(tuple(tuple(sum((-1)**((b ^ t).bit_count()) * v[t][k]
                                   for t in range(4) if (t & b) == t)
                               for k in range(5)) for b in range(4)))
    return ans

def pencil(q, profile):
    w = (1,) + profile  # 1, number of points, lines, incident pairs
    g, h = [tuple(sum(w[i]*b[i][k] for i in range(4)) for k in range(5))
            for b in flag_basis(q)]
    return g, tuple(b-a for a, b in zip(g, h))

def quartic_disc(g):
    e, d, c, b, a = g
    I = 12*a*e - 3*b*d + c*c
    J = 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*b*b*e - 2*c**3
    D, rem = divmod(4*I**3-J*J, 27)
    assert rem == 0
    return D

def interpolant(values):
    # 6! times the polynomial, in ascending powers of y.
    v, basis, ans = values[:], [1], [0]*7
    for j in range(7):
        c = factorial(6)//factorial(j)*v[0]
        for k, b in enumerate(basis):
            ans[k] += c*b
        basis = [a-j*b for a, b in zip([0]+basis, basis+[0])]
        v = [b-a for a, b in zip(v, v[1:])]
    return sp.Poly.from_list(ans[::-1], y, domain=sp.ZZ)

def variations(signs):
    s = [i for i in signs if i]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(g):
    p = sp.Poly.from_list(g[::-1], z, domain=sp.ZZ)
    s = p.sqf_part().sturm()
    vm = variations([sp.sign(t.LC())*(-1)**t.degree() for t in s])
    v0 = variations([sp.sign(t.eval(0)) for t in s])
    return p.degree(), s[0].degree(), vm, v0

def plane(q):
    pts = [(1,i,j) for i in range(q) for j in range(q)]
    pts += [(0,1,j) for j in range(q)] + [(0,0,1)]
    if q == 4:
        mul = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
        def orth(p, l):
            return (mul[p[0]][l[0]] ^ mul[p[1]][l[1]] ^ mul[p[2]][l[2]]) == 0
    else:
        def orth(p, l):
            return sum(a*b for a,b in zip(p,l)) % q == 0
    lines = [sum(1 << i for i,p in enumerate(pts) if orth(p,l)) for l in pts]
    assert all(l.bit_count() == q+1 for l in lines)
    return pts, lines

def record_mask(reps, lines, N, label):
    n = N.bit_count()
    if n < 3:
        return
    sizes = [(l & N).bit_count() for l in lines]
    if max(sizes) == n:
        return
    secants = [s for s in sizes if s >= 2]
    reps.setdefault((n, len(secants), sum(secants)), label)

def configs(q):
    reps = {}
    V = q*q+q+1
    if q in (2,3,4):
        pts, lines = plane(q)
        anchor = sum(1 << pts.index(p) for p in ((1,0,0),(0,1,0),(0,0,1)))
        free = ((1 << V)-1) ^ anchor
        sub = free
        while True:
            N = anchor | sub
            record_mask(reps, lines, N, ("point-mask", N))
            if not sub:
                break
            sub = (sub-1) & free
    if q in (5,7,11,17):
        pts, lines = plane(q)
        full = (1 << V)-1
        for kind in ("conic-normals", "pencil"):
            U = 0
            for t in range(q):
                normal = (1,t,t*t % q) if kind == "conic-normals" else (0,1,t)
                U |= lines[pts.index(normal)]
                for B in (U,full ^ U):
                    record_mask(reps, lines, B, ("point-mask", B))
                    # Thin a single distinguished line, retaining alternate points on it.
                    L = lines[pts.index((1,0,0))]
                    cut = sum(1 << i for i in range(0,V,2) if L & (1 << i))
                    record_mask(reps, lines, B & ~cut, ("point-mask", B & ~cut))
    for k in sorted({2,3,4,q//4,q//2,q-1,q,q+1}):
        if not 2 <= k <= q+1:
            continue
        for center in (0,1):
            # k pencil lines, with or without their common point.
            n = k*q+center
            reps.setdefault((n,k+q*q,k*(q+center)+k*q*q),
                            ("pencil",k,"retain-center",center))
    for s in (2,3,4,5,7,8,11,16,32):
        h = s*s
        while h < q:
            h *= s
        if h == q:
            v = s*s+s+1
            reps.setdefault((v,v,v*(s+1)), ("subplane",s))
            if q-s >= 2:
                reps.setdefault((V-v,V,(V-v)*(q+1)), ("subplane-complement",s))
    reps.setdefault((3,3,6), "coordinate-triangle")
    return reps

def run():
    control = pencil(2,(7,7,21))[0]
    assert control == (2097152,114913280,747999008,833289048,86132160), control
    total = Counter()
    for q in (2,3,4,5,7,9,11,16,17,25,31,49,64,101,121,256,1009,1024,65537):
        reps = configs(q)
        stats, transitions, rootcounts = Counter(), Counter(), Counter()
        for profile, label in reps.items():
            g, b = pencil(q,profile)
            at = lambda j: tuple(c+j*t for c,t in zip(g,b))
            D = interpolant([quartic_disc(at(j)) for j in range(7)])
            assert D.eval(8) == 720*quartic_disc(at(8))
            lc = sp.Poly.from_list([b[4],g[4]], y, domain=sp.ZZ)
            assert not D.is_zero and not lc.is_zero, (q,profile,g,b)
            stats["positive_shift_coeffs"] += int(all(v > 0 for v in D.all_coeffs()))
            critical = (D.primitive()[1]*lc.primitive()[1]).sqf_part()
            intervals = critical.intervals(eps=sp.Rational(1,4))
            positive = [(a,c) for (a,c),_ in intervals if c > 0 or a == c == 0]
            transitions[len(positive)] += 1
            samples = {0}
            for a,c in positive:
                samples.update(j for j in range(int(sp.floor(a))-1,int(sp.ceiling(c))+2) if j>=0)
            for j in sorted(samples):
                t = at(j)
                deg, sfdeg, vm, v0 = sturm(t)
                rootcounts[deg,sfdeg,vm,v0] += 1
                if vm-v0 != sfdeg and t[0] != 0:
                    print("DEFICIT q,profile,N,m,gamma,Sturm:",q,profile,label,j+1,t,
                          (deg,sfdeg,vm,v0),flush=True)
                    return
            stats["profiles"] += 1
            stats["integer_samples"] += len(samples)
        print("q",q,dict(stats),"critical roots in m>=1:",dict(transitions),
              "Sturm (deg,sqf,V-,V0):",dict(rootcounts),flush=True)
        total.update(stats)
        if q in (2,4,17,65537):
            print("  coordinate triangle: G(1), coefficient of m-1:",
                  pencil(q,(3,3,6)),flush=True)
    print("TOTAL",dict(total))
run()
```
