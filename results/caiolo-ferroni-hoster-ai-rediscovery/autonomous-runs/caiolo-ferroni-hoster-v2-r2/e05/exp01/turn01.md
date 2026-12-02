```python
from functools import cache
from math import comb, gcd, sqrt, isfinite
from random import Random
import numpy as np
import sympy as sp

def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def lin(deg, terms):
    out = [0] * (deg + 1)
    for a, p in terms:
        if a:
            for i, b in enumerate(p):
                out[i] += a*b
    return tuple(out)

@cache
def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return tuple(out)

# L_j is the gamma polynomial of 1+x+...+x^j, centered in degree j.
@cache
def L(j):
    if j <= 1:
        return (1,)
    return lin(j//2, [(1, L(j-1)), (-1, (0,) + L(j-2))])

def signfactor(g):
    return 1 if g % 2 else -1

@cache
def B(r):
    if not r:
        return (1,)
    return lin(r//2, ((signfactor(r-i)*comb(r,i), mul(B(i), L(r-i)))
                      for i in range(r)))

# Bottom-to-top entry of C^{-1} on B_f x L(U_{q-1,q}).
@cache
def D(f, q):
    r = f+q-1
    terms = []
    for m in range(r):
        count = choose(f+q,m) - q*choose(f,m-q+1) - choose(f,m-q)
        terms.append((signfactor(r-m)*count, mul(B(m), L(r-m))))
    for i in range(f):
        terms.append((comb(f,i)*signfactor(f-i), mul(D(i,q), L(f-i))))
    return lin(r//2, terms)

def affine(n):
    d = (n-4)//2
    def spanning(k):
        return mul(B(n-k), L(k-4))
    base = lin(d, ((comb(n,k)*signfactor(k-3), spanning(k))
                   for k in range(4,n+1)))
    delta = [(0,)*(d+1) for _ in range(n-1)]
    for s in range(3,n-1):
        q = n-s
        terms = [(-(choose(s,k)+q*choose(s,k-1))*signfactor(k-3), spanning(k))
                 for k in range(4,s+2)]
        terms += [(comb(s,k)*signfactor(k-2), mul(D(s-k,q), L(k-3)))
                  for k in range(3,s+1)]
        delta[s] = lin(d, terms)
    return base, delta

def evalneg(p, u, v):
    # v^deg(p) * p(-u/v), including zeros in a fixed-degree coefficient vector.
    a, w = p[-1], 1
    for b in reversed(p[:-1]):
        w *= v
        a = b*w - u*a
    return a

def sturm(p):
    t = sp.Symbol("t")
    P = sp.Poly.from_list(list(reversed(p)), t, domain=sp.ZZ)
    Q = P.sqf_part()
    a = [int(c) for c in Q.all_coeffs()][::-1]
    b = [i*a[i] for i in range(1,len(a))]
    seq = [a]
    while b:
        seq.append(b)
        r = a[:]
        while r and len(r) >= len(b):
            k = len(r)-len(b)
            c, m = r[-1], abs(b[-1])
            if b[-1] < 0:
                c = -c
            r = [m*v for v in r]
            for j, v in enumerate(b):
                r[j+k] -= c*v
            while r and not r[-1]:
                r.pop()
            if r:
                h = gcd(*r)
                if h > 1:
                    r = [v//h for v in r]
        a, b = b, [-v for v in r]
    def var(values):
        z = [v > 0 for v in values if v]
        return sum(i != j for i,j in zip(z,z[1:]))
    return (P.degree(), Q.degree(),
            var([s[-1]*(-1)**(len(s)-1) for s in seq]), var([s[0] for s in seq]))

# Fix one largest line of size l. All other j-lines use binom(j,2) unused
# pairs, and at least binom(j-1,2) pairs outside this largest line.
# Enumerate vertices of the resulting two-budget relaxation, not just
# integer histograms that happen to be visited in a packing search.
def vertices(n, l):
    P, A = comb(n,2)-comb(l,2), comb(n-l,2)
    J = list(range(3,min(l,n-l+1)+1))
    v = [(1,0,0,0,0)]
    for j in J:
        p, a = comb(j,2), comb(j-1,2)
        if P*a <= A*p:
            v.append((p,j,P,0,0))
        else:
            v.append((a,j,A,0,0))
        for k in J:
            if k <= j:
                continue
            b, c = comb(k,2), comb(k-1,2)
            h, i, den = P*c-A*b, A*p-P*a, p*c-a*b
            if h > 0 and i > 0:
                v.append((den,j,h,k,i))
    return v

def relaxation(n, base, delta):
    d = len(base)-1
    verts = {l:vertices(n,l) for l in range(3,n-1)}
    states = {l:[] for l in verts}
    common = []
    def record(history, sign, pt):
        if sign and (not history or sign != history[-1][0]):
            history.append((sign,pt))
    def process(b, a, pt):
        signs = {(b>0)-(b<0)}  # also include the uniform case
        for l, vs in verts.items():
            ref = b+a[l]
            pos = neg = True
            for den,j,h,k,i in vs:
                z = den*ref + h*a[j] + i*a[k]
                pos &= z > 0
                neg &= z < 0
                if not pos and not neg:
                    break
            sg = int(pos)-int(neg)
            record(states[l],sg,pt)
            signs.add(sg)
        record(common,signs.pop() if len(signs)==1 else 0,pt)
    process(base[0], [p[0] for p in delta], (0,1))
    for e in range(-n-2, 2*n.bit_length()+3):
        for j in range(16,32):
            u,v = j << max(e,0), 16 << max(-e,0)
            h = gcd(u,v)
            u,v = u//h,v//h
            process(evalneg(base,u,v), [evalneg(p,u,v) for p in delta], (u,v))
    process((-1)**d*base[-1], [(-1)**d*p[-1] for p in delta], (1,0))
    misses = [(l,len(hist)-1) for l,hist in states.items() if len(hist)-1 != d]
    return misses, common

def rootscore(poly):
    roots = np.roots(np.array(poly[::-1],dtype=float)/max(poly))
    if (len(roots) != len(poly)-1 or
        any(not isfinite(z.real) or z.real >= 0 or
            abs(z.imag) > 1e-8*abs(z.real) for z in roots)):
        return None
    roots = sorted(-float(z.real) for z in roots)
    return min((b-a)/b for a,b in zip(roots,roots[1:]))

def randomblock(n, blocks, size, rng):
    forbidden = [0]*n
    for b in blocks:
        w = b
        while w:
            x = w & -w
            forbidden[x.bit_length()-1] |= b
            w ^= x
    points = list(range(n))
    for _ in range(3):
        rng.shuffle(points)
        mask = ban = 0
        for i in points:
            x = 1 << i
            if not (x & ban):
                mask |= x
                ban |= forbidden[i]
                if mask.bit_count() == size:
                    return mask
    return 0

def labels(blocks):
    return [tuple(i for i in range(b.bit_length()) if b>>i&1) for b in blocks]

def search(n, base, delta):
    rng = Random(730300+n)
    scores = {}
    best = None
    def assess(blocks):
        nonlocal best
        key = tuple(sorted(b.bit_count() for b in blocks))
        if key in scores:
            return scores[key]
        assert all((a&b).bit_count() <= 1 for i,a in enumerate(blocks) for b in blocks[:i])
        p = lin(len(base)-1, [(1,base)]+[(key.count(s),delta[s]) for s in set(key)])
        sc = rootscore(p)
        if sc is None:
            cert = sturm(p)
            if cert[1] != cert[2]-cert[3]:
                print("CANDIDATE",n,labels(blocks),p,cert,flush=True)
                raise SystemExit
            sc = 0.0  # numerical anomaly, already decided exactly
        scores[key] = sc
        if best is None or sc < best[0]:
            best = (sc,blocks[:],p)
        return sc
    for trial in range(48):
        l = 3 + trial % (n-4) if trial < n-4 else rng.randint(3,n-2)
        blocks = [(1<<l)-1]
        if trial % 3:
            common = trial % 2
            cap = min(l,n-l+common)
            if cap >= 3:
                size = cap if trial % 4 else rng.randint(3,cap)
                blocks += [(((1<<(size-common))-1)<<l) | common]
        fixed = len(blocks)
        cap = min(b.bit_count() for b in blocks)
        cap = min(cap,n-l+1)
        sc = assess(blocks)
        for step in range(90):
            other = blocks[:]
            if len(other)>fixed and rng.random()<0.45:
                other.pop(rng.randrange(fixed,len(other)))
            if len(other)==len(blocks) or rng.random()<0.62:
                size = 3 if rng.random()<0.45 else rng.randint(3,cap)
                b = randomblock(n,other,size,rng)
                if b:
                    other.append(b)
            z = assess(other)
            if z <= sc or rng.random()<0.17:
                blocks,sc = other,z
    return len(scores),best

total = covered = 0
for n in list(range(8,33))+[36,40]:
    base, delta = affine(n)
    misses, common = relaxation(n,base,delta)
    count,(gap,blocks,p) = search(n,base,delta)
    cert = sturm(p)
    assert cert[1] == cert[2]-cert[3] and p[0] > 0
    total += count
    covered += (not misses)
    print("n",n,"degree",len(base)-1,"packing_histograms",count,
          "best_relative_gap",round(gap,8),"Sturm(deg,sqf,V-,V0)",cert,
          "two_budget_misses",misses,"global_common_changes",len(common)-1,flush=True)
    if n in (8,16,40):
        print("example_sizes",sorted(b.bit_count() for b in blocks),"G_ascending",p,flush=True)
    if n in (8,40):
        print("example_blocks",labels(blocks),"global_sign_points(|t|)",common,flush=True)
print("TOTAL distinct (n,histogram)",total,"n with complete two-budget exclusion",covered)
```
