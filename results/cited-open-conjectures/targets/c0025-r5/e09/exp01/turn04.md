```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import gcd, isqrt, lcm, prod
from random import Random

from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

# Rational class censuses certified by the normalizer counts in turn 2.
# Each entry gives natural cycle shape, ordinary centralizer, class multiplicity.
DATA = {
    23: """
1^23 10200960 1
1^7.2^8 2688 1
1^5.3^6 180 1
1^3.2^2.4^4 32 1
1^3.5^4 15 1
1.2^2.3^2.6^2 12 1
1^2.7^3 14 2
1.2.4.8^2 8 1
1.11^2 11 2
2.7.14 14 2
3.5.15 15 2
23 23 2""",
    24: """
1^24 244823040 1
1^8.2^8 21504 1
2^12 7680 1
1^6.3^6 1080 1
3^8 504 1
1^4.2^2.4^4 128 1
2^4.4^4 384 1
4^6 96 1
1^4.5^4 60 1
1^2.2^2.3^2.6^2 24 1
6^4 24 1
1^3.7^3 42 2
1^2.2.4^4 1 1
2^2.10^2 20 1
1^2.11^2 11 1
2.4.6.12 12 1
12^2 12 1
1.2.7.14 14 2
1.3.5.15 15 2
3.21 21 2
1.23 23 2""".replace("1^2.2.4^4 1 1", "1^2.2.4.8^2 16 1")
}

def parse_shape(s):
    out = []
    for token in s.split("."):
        a, *m = map(int, token.split("^"))
        out += [a] * (m[0] if m else 1)
    return tuple(sorted(out))

def shape(p, n):
    seen = set()
    parts = []
    for j in range(n):
        if j in seen:
            continue
        i, k = j, 0
        while i not in seen:
            seen.add(i)
            i = p[i]
            k += 1
        parts.append(k)
    return tuple(sorted(parts))

def image(bits, p):
    result = 0
    while bits:
        bit = bits & -bits
        result |= 1 << p[bit.bit_length()-1]
        bits ^= bit
    return result

a = bytes(list(range(1,23)) + [0,23])
b = bytearray(range(24))
for cyc in [(3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)]:
    for i,j in zip(cyc,cyc[1:]+cyc[:1]):
        b[i-1] = j-1
b = bytes(b)
c = bytes([23]+[(-pow(j,-1,23))%23 for j in range(1,23)]+[0])
one = bytes(range(24))
ALL = (1<<24)-1
poly = sum(1<<j for j in (11,10,6,5,4,2,0))
code = [0]
for j in range(12):
    code += [x ^ (poly<<j) for x in code]
code = {x | ((x.bit_count()%2)<<23) for x in code}
assert len(code)==4096 and all(image(x,g) in code for g in (a,b,c) for x in code)

def partitions(n, top):
    if n==0:
        yield ()
    else:
        for i in range(min(n,top),0,-1):
            for tail in partitions(n-i,i):
                yield (i,)+tail

# Exact LLL for the character inner product, retaining Gram-Schmidt data.
def reduce_basis(rows, dot):
    B = hermite_normal_form(Matrix(rows).T).T.tolist()
    B = [list(map(int,v)) for v in B]
    d = len(B)
    mu = [[F(0)]*d for _ in B]
    norm = []
    for i,x in enumerate(B):
        for j in range(i):
            mu[i][j] = (dot(x,B[j])-sum(mu[i][t]*mu[j][t]*norm[t]
                                         for t in range(j)))/norm[j]
        norm.append(F(dot(x,x))-sum(mu[i][t]**2*norm[t] for t in range(i)))
        assert norm[-1]>0
    k = 1
    while k<d:
        for j in range(k-1,-1,-1):
            r = (mu[k][j]+F(1,2)).__floor__()
            if r:
                B[k] = [x-r*y for x,y in zip(B[k],B[j])]
                for t in range(j):
                    mu[k][t] -= r*mu[j][t]
                mu[k][j] -= r
        u = mu[k][k-1]
        if norm[k] >= (F(3,4)-u*u)*norm[k-1]:
            k += 1
            continue
        v, w = norm[k-1], norm[k]
        new = w+u*u*v
        mu[k][k-1] = u*v/new
        norm[k-1], norm[k] = new, v*w/new
        B[k-1], B[k] = B[k], B[k-1]
        for j in range(k-1):
            mu[k-1][j], mu[k][j] = mu[k][j], mu[k-1][j]
        for i in range(k+1,d):
            t = mu[i][k]
            mu[i][k] = mu[i][k-1]-u*t
            mu[i][k-1] = t+mu[k][k-1]*mu[i][k]
        k = max(1,k-1)
    return B,mu,norm

def short_vectors(B,mu,norm):
    C = len(B)
    coeff = [0]*C
    ans = {1:set(),2:set()}
    def rec(i,left):
        if i<0:
            s = 2-left
            if s in (1,2):
                v = tuple(sum(t*b[j] for t,b in zip(coeff,B)) for j in range(C))
                if v[0]>0:
                    ans[int(s)].add(v)
            return
        shift = sum((coeff[j]*mu[j][i] for j in range(i+1,C)), F(0))
        cap = left/norm[i]
        radius = isqrt(cap.numerator//cap.denominator)+1
        center = (-shift).__floor__()
        for t in range(center-radius,center+radius+2):
            rem = left-(t+shift)**2*norm[i]
            if rem>=0:
                coeff[i] = t
                rec(i-1,rem)
    rec(C-1,F(2))
    return ans

def compute(n, previous=None):
    records = [line.split() for line in DATA[n].splitlines() if line.strip()]
    names = [s for s,_,_ in records]
    shapes = list(map(parse_shape,names))
    Z = [int(z) for _,z,_ in records]
    num = [int(t) for _,_,t in records]
    N, C = Z[0], len(names)
    triv = (1,)*C
    mass = [t*(N//z) for t,z in zip(num,Z)]
    assert sum(mass)==N and all(sum(k)==n for k in shapes)
    orders = [lcm(*k) for k in shapes]
    index = {k:i for i,k in enumerate(shapes)}
    pmap = [[index[tuple(sorted(t//gcd(t,d) for t in k for _ in range(gcd(t,d))))]
             for d in range(m+1)] for k,m in zip(shapes,orders)]
    def dot(v,w):
        t,r = divmod(sum(a*b*s for a,b,s in zip(v,w,mass)),N)
        assert not r
        return t

    reps = {shapes[0]:one}
    p, rng = one, Random(n*325+89)
    gt = [g.ljust(256,b"\0") for g in ((a,b) if n==23 else (a,b,c))]
    for _ in range(200000):
        p = p.translate(rng.choice(gt))
        reps.setdefault(shape(p,n),p)
        if len(reps)==C:
            break
    assert set(reps)==set(shapes)
    reps = [reps[k] for k in shapes]

    actions = {}
    for d in range(1,6):
        vals = []
        for k in shapes:
            f = [1]+[0]*d
            for t in k:
                for j in range(d,t-1,-1):
                    f[j] += f[j-t]
            vals.append(f[d])
        actions[f"{d}-subsets"] = tuple(vals)
    for wt in (8,12):
        for inf in ((False,True) if n==23 else (None,)):
            X = [x for x in code if x.bit_count()==wt and (inf is None or bool(x>>23)==inf)]
            actions[f"Golay weight {wt}, infinity={inf}"] = tuple(
                sum(image(x,p)==x for x in X) for p in reps)
    X = [x for x in code if x.bit_count()==12 and x<1<<23]
    actions["complementary dodecad pairs"] = tuple(
        sum(image(x,p) in (x,x^ALL) for x in X) for p in reps)

    transitive = {}
    for name,v in actions.items():
        orbits = dot(v,triv)
        if orbits!=1:
            print("Not a single coset action:",n,name,"orbits",orbits)
            continue
        transitive[name] = v
        zeros = [j for j,t in enumerate(v) if not t]
        D = sum(mass[j] for j in zeros)
        print("ACTUAL",n,name,"degree/rank",v[0],dot(v,v),"D,delta,gap",
              D,F(D,N),325*D-89*N,"zeros",[names[j] for j in zeros],flush=True)

    rows = [triv,*actions.values()]
    for i,m in enumerate(orders):
        vals = [N*pmap[i][:m].count(j) for j in range(C)]
        assert all(v%(m*s)==0 for v,s in zip(vals,mass))
        rows.append(tuple(v//(m*s) for v,s in zip(vals,mass)))

    # Add restrictions of genuine S_n irreducibles, evaluated by bead moves
    # (Murnaghan-Nakayama). These improve the integral lattice, not just its span.
    @cache
    def mn(bits,k):
        if not k:
            return 1
        r = k[0]
        dest = (bits>>r) & ~bits
        value = 0
        while dest:
            lo = dest & -dest
            hi = lo<<r
            sign = -1 if (bits & (hi-lo)).bit_count()%2 else 1
            value += sign*mn(bits^lo^hi,k[1:])
            dest ^= lo
        return value
    for d in range(9):
        for lam in partitions(d,n-d):
            lam = (n-d,)+lam
            bits = sum(1<<((lam[i] if i<len(lam) else 0)+n-1-i) for i in range(n))
            rows.append(tuple(mn(bits,k[::-1]) for k in shapes))
    mn.cache_clear()

    if previous:
        sk,sm,S,oldrows = previous
        fusion = [index[tuple(sorted(k+(1,)))] for k in sk]
        for x in oldrows:
            v = [0]*C
            for i,j in enumerate(fusion):
                v[j] += sm[i]*x[i]*(N//S)
            assert all(t%s==0 for t,s in zip(v,mass))
            rows.append(tuple(t//s for t,s in zip(v,mass)))

    # Inversion already has as many class orbits as the full Galois group
    # (turn 2). Thus every non-singleton irreducible orbit is a conjugate pair.
    pairs_expected = sum(num)-C
    target_det = 2**pairs_expected
    oldidx = None
    for step in range(6):
        B,mu,norm = reduce_basis(rows,dot)
        det = prod(norm)
        assert len(B)==C and det.denominator==1
        idx = isqrt(int(det)//target_det)
        assert det==idx*idx*target_det
        print("LATTICE",n,"step",step,"index",idx,"basis norms",[dot(v,v) for v in B],flush=True)
        if idx==1 or idx==oldidx:
            break
        oldidx = idx
        rows = list(B)
        for i,x in enumerate(B):
            for y in B[:i+1]:
                rows.append(tuple(a*b for a,b in zip(x,y)))
            ext = [triv,tuple(x)]
            for k in range(2,9):
                v = tuple(sum((-1)**(t-1)*ext[k-t][j]*x[pmap[j][t%orders[j]]]
                              for t in range(1,k+1)) for j in range(C))
                assert all(a%k==0 for a in v)
                ext.append(tuple(a//k for a in v))
            rows.extend(ext[2:])

    if idx!=1:
        print("Unresolved integral lattice index",idx,"for M",n,flush=True)
        return shapes,mass,N,B
    short = short_vectors(B,mu,norm)
    singles = short[1]
    pairs = [x for x in short[2] if all(dot(x,y)==0 for y in singles)]
    assert len(pairs)==pairs_expected and len(singles)+len(pairs)==C
    irr = sorted([(1,x) for x in singles]+[(2,x) for x in pairs],key=lambda t:(t[1][0],t[1]))
    assert irr[0]==(1,triv) and sum(x[0]**2//s for s,x in irr)==N
    print("GALOIS CONSTITUENTS",n,[(s,v[0]) for s,v in irr],flush=True)

    divs = [[k for k in range(1,m+1) if m%k==0] for m in orders]
    degrees = ((23,253,506,1288,1771,40320) if n==23
               else (24,276,759,1288,1771,2024,3795,40320))
    for degree in degrees:
        assert N%degree==0
        h = N//degree
        floor = sum(s for s,m in zip(mass,orders) if h%m)
        if 325*floor>=89*N:
            print("EXCLUDED before constituent enumeration",n,degree,"floor",F(floor,N))
            continue
        choices = [(s,x) for s,x in irr[1:] if x[0]<degree]
        def screen(rank=None,absent=frozenset()):
            survivors = {}
            totals = [0,0,0]
            def rec(i,d,r,v):
                if d==0:
                    if rank is not None and r!=rank:
                        return
                    totals[0] += 1
                    if min(v)<0 or any(t and (h%m or m in absent) for t,m in zip(v,orders)):
                        return
                    if any(h*t%z for t,z in zip(v,Z)):
                        return
                    totals[1] += 1
                    for j,ds in enumerate(divs):
                        exact = {}
                        for k in ds:
                            t = v[pmap[j][k]]-sum(y for e,y in exact.items() if k%e==0)
                            if t<0 or t%k:
                                return
                            exact[k] = t
                    totals[2] += 1
                    survivors[tuple(v)] = sum(w for w,t in zip(mass,v) if not t)
                    return
                if i==len(choices) or choices[i][1][0]>d:
                    return
                s,x = choices[i]
                end = d//x[0]
                if rank is not None:
                    end = min(end,isqrt((rank-r)//s))
                for t in range(end+1):
                    rec(i+1,d-t*x[0],r+s*t*t,[a+t*b for a,b in zip(v,x)])
            rec(0,degree-1,1,triv)
            assert len(survivors)==totals[-1] and survivors
            D = min(survivors.values())
            print("SCREEN",n,degree,"rank",rank,"absent",sorted(absent),"stage counts",totals,
                  "min D/delta/gap",D,F(D,N),325*D-89*N,
                  "strict",sum(325*t<89*N for t in survivors.values()),flush=True)
            return survivors
        wide = screen()
        sample = [(name,v) for name,v in transitive.items() if v[0]==degree]
        assert sample
        for name,v in sample:
            tight = screen(dot(v,v),set(orders)-{m for m,t in zip(orders,v) if t})
            assert v in wide and v in tight
            print("MATCH",n,name,[(x[0],dot(x,v)//s) for s,x in irr if dot(x,v)],flush=True)
    return shapes,mass,N,[v for s,v in irr]

m23 = compute(23)
compute(24,m23)
```
