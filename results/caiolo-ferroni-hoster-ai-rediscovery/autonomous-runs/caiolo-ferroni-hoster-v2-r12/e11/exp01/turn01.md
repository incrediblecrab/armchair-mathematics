```python
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="rectangle_chow_", dir=".")).resolve()
print("Workspace:", work, flush=True)
src = r'''
from collections import Counter
from functools import lru_cache
from time import monotonic
import sympy as sp

def build(a, b, u, v, maxrank=None, compress=True):
    # Anchor the last untouched vertex on each side. In coordinates relative
    # to these anchors the two fibers are (e_t, t*L, R), t=2,3 in GF(4).
    A, B = a-1, b-1
    n = a+b
    stop = min(n, maxrank or n)-1
    mscale = (1 << (2*n))//3
    def twice(z):
        lo, hi = z & mscale, (z >> 1) & mscale
        return hi | ((lo ^ hi) << 1)
    @lru_cache(None)
    def norm(z):
        if not z:
            return 0
        lead = (z.bit_length()-1)//2*2
        k = z >> lead
        return z if k == 1 else twice(z)^z if k == 2 else twice(z)
    def spread(k):
        return sum(((k>>i)&1) << (2*i) for i in range(k.bit_length()))
    points, bits = [], []
    for h in range(2):
        for R in range(1<<B):
            for L in range(1<<A):
                if L and R and (L >= 1<<u or R >= 1<<v):
                    continue
                left = spread(L)
                z = ((1 << (2*(A+B+h))) | (spread(R) << (2*A))
                     | (twice(left) if h == 0 else twice(left)^left))
                points.append(norm(z))
                bits.append(1 << (L | (R << A) | (h << (A+B))))
    N = len(points)
    assert len(set(points)) == N == 2**a+2**b-2+2*(2**u-1)*(2**v-1)
    E = sum(bits)
    # Elementary binary coordinate operations preserve the distinguished
    # rectangle subspace. Frobenius swaps the two fibers.
    gens = []
    for off, dim, sub in [(0,A,u), (A,B,v)]:
        for i in range(dim):
            for j in range(dim):
                if j == i or (i >= sub and j < sub):
                    continue
                delta = 1 << (off+i)
                mask = sum(bit for bit in bits
                           if not ((bit.bit_length()-1) & delta)
                           and ((bit.bit_length()-1) & (1 << (off+j))))
                gens.append((delta,mask))
    delta = 1 << (A+B)
    gens.append((delta, E & ((1<<delta)-1)))
    if not compress:
        gens = []
    sizes, covers = [[0]], []
    states = [(0,tuple(points))]
    tick = monotonic()
    for level in range(stop):
        orbit, children, child_sizes, links = {}, [], [], []
        for flat, residues in states:
            classes = {}
            for z, bit in zip(residues, bits):
                if z:
                    classes[z] = classes.get(z,0) | bit
            row = Counter()
            for z, extra in classes.items():
                target = flat | extra
                idx = orbit.get(target)
                if idx is None:
                    idx = len(children)
                    orbit[target] = idx
                    stack = [target]
                    while stack:
                        cur = stack.pop()
                        for shift, mask in gens:
                            sw = (cur ^ (cur >> shift)) & mask
                            nxt = cur ^ sw ^ (sw << shift)
                            if nxt not in orbit:
                                orbit[nxt] = idx
                                stack.append(nxt)
                    shift = 2*((z.bit_length()-1)//2)
                    z2 = twice(z)
                    mul = (0,z,z2,z^z2)
                    rem = (tuple(norm(w ^ mul[(w>>shift)&3]) for w in residues)
                           if level+1 < stop else ())
                    children.append((target,rem))
                    child_sizes.append(target.bit_count())
                row[idx] += 1
            links.append(tuple(row.items()))
        print("rank",level+1,"actual flats",len(orbit),"orbits",len(children),
              "elapsed",round(monotonic()-tick,2),flush=True)
        covers.append(links)
        sizes.append(child_sizes)
        states = children
        del orbit
    return N, sizes, covers

def solve(data, r):
    N, sizes, covers = data
    # One exact integer evaluation packs the coefficients without carries.
    # A saturated chain has <= N choices per step; at most 2^r subchains
    # per saturated chain; the product of the l1 norms of the C factors
    # is <= 2^r. Allow another factor of two for the terminal Z factor.
    width = r*(N.bit_length()+3)+5
    X = 1 << width
    C = [(-1)**j*((X**(j+1)-1)//(X-1)) for j in range(r+1)]
    above = []
    for k in range(r-1,-1,-1):
        layer = []
        for idx, s in enumerate(sizes[k]):
            sums = {}
            if k < r-1:
                for ci, mult in covers[k][idx]:
                    w = mult*(sizes[k+1][ci]-s)
                    for key, val in above[ci].items():
                        sums[key] = sums.get(key,0) + w*val
            val = (-X)**(r-k)-C[r-k]
            for (j,t), total in sums.items():
                # For fixed F, the covers of L in F partition F minus L.
                quotient, rem = divmod(total,t-s)
                assert rem == 0
                sums[j,t] = quotient
                val -= C[j-k]*quotient
            sums[k,s] = val
            layer.append(sums)
        above = layer
    val = above[0][0,0]
    h = [(val >> (width*i)) & (X-1) for i in range(r)]
    assert val >> (width*r) == 0 and h == h[::-1] and h[0] > 0
    from math import comb
    g = []
    for i in range((r-1)//2+1):
        g.append(h[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)))
    y = sp.Symbol("y")
    q = sp.Poly.from_list(g,y,domain=sp.ZZ)
    counts = [0,0,0]
    sqf = []
    for f, exp in q.sqf_list()[1]:
        zero = int(f.eval(0)==0)
        if zero:
            f = f.exquo(sp.Poly(y,y,domain=f.domain))
        neg = pos = 0
        if f.degree():
            seq = f.sturm()
            def variation(values):
                signs = [sp.sign(t) for t in values if t]
                return sum(int(a!=b) for a,b in zip(signs,signs[1:]))
            vm = variation([p.LC()*(-1)**p.degree() for p in seq])
            vz = variation([p.eval(0) for p in seq])
            vp = variation([p.LC() for p in seq])
            neg, pos = vm-vz, vz-vp
        counts = [x+y for x,y in zip(counts,(neg,zero,pos))]
        sqf.append((f.degree()+zero,exp,neg,zero,pos))
    print("r",r,"H ascending",h,"Q descending",g,
          "sqf(deg,exp,neg,zero,pos)",sqf,flush=True)
    return g, sqf
'''
(work / "rect.py").write_text(src)
exec(compile(src, str(work / "rect.py"), "exec"))
data = build(4,4,2,2)
for r in (7,8):
    solve(data,r)
```
