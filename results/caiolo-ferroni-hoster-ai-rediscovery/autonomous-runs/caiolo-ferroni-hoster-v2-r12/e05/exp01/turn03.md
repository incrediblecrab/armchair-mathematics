```python
from functools import cache
from itertools import permutations, product
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, gcd
from time import monotonic

start = monotonic()
D = range(1, 8)
FULL = 254
def mask(xs):
    return sum(1 << x for x in xs)

@cache
def span(m):
    v = {0}
    for d in D:
        if m >> d & 1:
            v |= {a ^ d for a in v}
    return mask(v - {0})

SP = sorted({span(m) for m in range(256)})
dim = {p: (p.bit_count()+1).bit_length()-1 for p in SP}
sub = {p: tuple(q for q in SP if not q & ~p) for p in SP}
join = {(p,q): span(p|q) for p in SP for q in SP}
group = []
for a,b,c in permutations(D, 3):
    if a ^ b == c:
        continue
    f = (0,a,b,a^b,c,a^c,b^c,a^b^c)
    group.append((f, tuple(mask(f[d] for d in range(8) if m>>d&1)
                           for m in range(256))))
assert len(group) == 168 and len(SP) == 16

@cache
def images(i,c):
    standard = (1 << (1 << dim[c])) - 2
    ds = tuple(d for d in D if c >> d & 1)
    out = {}
    for f,im in group:
        if im[c] == standard:
            k = tuple(f[d] for d in ds)
            out[k] = min(out.get(k,256), im[i])
    return out

@cache
def canon(i,j,c):
    a,b = images(i,c),images(j,c)
    u,v = min((a[k],b[k]) for k in a)
    return u,v,(1 << (1 << dim[c]))-2

@cache
def base(g):
    i,j,c = g
    return dim[span(i)] + dim[span(j)] - dim[c]

@cache
def side(i,c):
    out = []
    for p in sub[span(i)]:
        ip = i & (p|1)  # bit zero, if present, represents a pure-fiber column direction
        if span(ip) == p:
            pc = p&c
            for w in sub[pc]:
                out.append((p,ip,w,dim[p]-dim[pc],dim[pc]-dim[w]))
    return out

@cache
def terms(g):
    i,j,c = g
    counts = Counter()
    for p,ip,w,e,m in side(i,c):
        for q,jq,v,f,n in side(j,c):
            if (v&p)&~w or (w&q)&~v:
                continue
            if (i & (join[p,v]|1)) != ip or (j & (join[q,w]|1)) != jq:
                continue
            counts[canon(ip,jq,w&v),e,m,f,n] += 1
    return tuple((*key,z) for key,z in counts.items())

@cache
def gauss(n,k):
    return 1 if k==0 or k==n else gauss(n-1,k-1)+(gauss(n-1,k)<<k)

@cache
def choices(s,e,m,empty):
    out = []
    for k in range(1 if empty else s+1):
        a = s-k
        if a >= m:
            z = gauss(s,k) << (a*e)
            for h in range(m):
                z *= (1<<a)-(1<<h)
            out.append((k,z))
    return out

# Positive coefficients fit in 224 bits: H*(1) <= 2^r |E|^r,
# since flag h counts descent sets, and a maximal flag specifies r labels.
BITS = 224
RAD = 1 << BITS
def finish(z):
    if len(z)==1:
        return 1,1
    u = v = 0
    for j in range(1,len(z)):
        a = z[j] if j%2 else -z[j]
        b = a << (BITS*j)
        u += b-a
        v += b
    h,rem = divmod(u,RAD-1)
    assert rem == 0
    return h+v,h

@cache
def solve(g,s,t):
    r = base(g)+s+t
    if not r:
        return 1,1
    sums = [0]*(r+1)
    diag = 0
    for child,e,m,f,n,z in terms(g):
        delta = r-base(child)
        right = choices(t,f,n,not child[1])
        for k,a in choices(s,e,m,not child[0]):
            za = z*a
            for l,b in right:
                gap = delta-k-l
                if gap:
                    assert gap>0
                    sums[gap] += za*b*solve(child,k,l)[0]
                else:
                    assert (child,k,l)==(g,s,t)
                    diag += za*b
    assert diag==1 and sums[r]==1
    return finish(sums)

def decode(z,r):
    h = []
    for _ in range(r):
        h.append(z % RAD)
        z >>= BITS
    assert z==0 and h==h[::-1] and h[0]>0
    return tuple(h)

def gamma(h):
    n = len(h)-1
    q = []
    for k in range(n//2+1):
        q.append(h[k]-sum(a*comb(n-2*j,k-j) for j,a in enumerate(q)))
    return tuple(q)

def primitive(p):
    g = gcd(*p)
    return [v//g for v in p] if g>1 else p

def variations(signs):
    a = [s for s in signs if s]
    return sum((u>0)!=(v>0) for u,v in zip(a,a[1:]))

@cache
def sturm(p):
    a = primitive(list(p))
    d = len(a)-1
    assert d>=1
    b = primitive([a[i]*(d-i) for i in range(d)])
    chain = [a,b]
    while len(b)>1:
        # Positive rescalings give the signs of the ordinary Sturm chain.
        v = b if b[0]>0 else [-k for k in b]
        w = a
        while len(w)>=len(v):
            lead = w[0]
            w = [v[0]*u for u in w]
            for i,k in enumerate(v):
                w[i] -= lead*k
            pos = next((i for i,k in enumerate(w) if k),len(w))
            w = primitive(w[pos:]) if pos<len(w) else []
        if not w:
            import sympy as sp
            x = sp.Symbol("x")
            sq = sp.Poly.from_list(list(p),x,domain=sp.QQ).sqf_part().clear_denoms(convert=True)[1]
            return sturm(tuple(map(int,sq.all_coeffs())))
        a,b = b,[-k for k in w]
        chain.append(b)
    return (d,variations([(-1)**(len(w)-1)*w[0] for w in chain]),
            variations([w[-1] for w in chain]), (p[-1]>0)-(p[-1]<0))

def at(p,x):
    n,d = x.numerator,x.denominator
    a,powd = p[0],1
    for c in p[1:]:
        powd *= d
        a = a*n+c*powd
    return a

def cuts(polys):
    deg = len(next(iter(polys)))-1
    grid = sorted({-Fraction(16+i,16)*Fraction(2)**k
                   for k in range(-14,14) for i in range(16)})
    s = (-1)**deg
    chosen = []
    for x in grid:
        if len(chosen)==deg-1:
            break
        if all(s*at(p,x)<0 for p in polys):
            chosen.append(str(x))
            s = -s
    return chosen if len(chosen)==deg-1 and all(s*p[-1]<0 for p in polys) else None

def direct22(I,J):
    E = mask({(a<<3)|d for a in range(4) for d in I} |
             {(b<<5)|d for b in range(4) for d in J})
    layers = [{1}]
    while True:
        nxt = set()
        for W in layers[-1]:
            outside = E&~W
            pts,tmp = [],W
            while tmp:
                bit = tmp&-tmp
                pts.append(bit.bit_length()-1)
                tmp -= bit
            while outside:
                v = (outside&-outside).bit_length()-1
                coset = sum(1<<(u^v) for u in pts)
                nxt.add(W|coset)
                outside &= ~coset
        if not nxt:
            break
        layers.append(nxt)
    assert len(layers)==8 and len(layers[-1])==1
    old = []
    for r,layer in enumerate(layers):
        arr = []
        for W in layer:
            sums = [0]*(r+1)
            for l,subset in enumerate(old):
                sums[r-l] = sum(b for L,b in subset if L&W==L)
            b,h = finish(sums)
            arr.append((W,b))
        old.append(arr)
    return tuple(map(len,layers)),decode(h,7)

seedI,seedJ = (1,2,4,7),(1,3,5,6)
seed = canon(mask(seedI),mask(seedJ),FULL)
spanning = [i for i in range(0,256,2) if span(i)==FULL]
orbits = Counter(canon(i,j,FULL) for i,j in product(spanning,repeat=2))
assert sum(orbits.values())==len(spanning)**2
print("Spanning nonzero direction sets, labelled pairs, GL orbits:",
      len(spanning), sum(orbits.values()),len(orbits),flush=True)
dims = [(u,u) for u in range(2,8)] + [(s,t) for s,t in product(range(2,8),repeat=2) if s!=t]
seen = defaultdict(set)
for zi,zj in [(0,0),(1,0),(1,1)]:
    # (0,1) is covered by swapping both sides and s,t in (1,0).
    layers,h0 = direct22(seedI+((0,) if zi else ()),seedJ+((0,) if zj else ()))
    current = canon(seed[0]|zi,seed[1]|zj,FULL)
    assert h0==decode(solve(current,2,2)[1],7)
    print("zero flags",zi,zj,"direct seed 2,2 flat counts",layers,"H",h0,flush=True)
    stats,overlap = Counter(),Counter()
    for idx,((i,j,c),orbit_size) in enumerate(sorted(orbits.items()),1):
        g = canon(i|zi,j|zj,c)
        for s,t in dims:
            r = s+t+3
            h = decode(solve(g,s,t)[1],r)
            q = gamma(h)
            sig = sturm(q)
            d = (r-1)//2
            if sig != (d,d,0,1):
                print("EXCEPTION masks use bit d; I,J,s,t,H,Q,Q-Sturm,H-Sturm:",
                      g[:2],s,t,h,q,sig,sturm(h),flush=True)
            stats[r,sig] += 1
            overlap[(i&j).bit_count()] += 1
            seen[r].add(q)
        if idx%40==0:
            print("progress",zi,zj,idx,"seconds",round(monotonic()-start,1),flush=True)
    print("zero flags",zi,zj,"rank/Sturm counts",sorted(stats.items()),
          "overlap counts",sorted(overlap.items()),"total",sum(stats.values()),flush=True)
    print("cumulative distinct Q by rank:",[(r,len(p)) for r,p in sorted(seen.items())],
          "seconds",round(monotonic()-start,1),flush=True)
    if not (zi or zj):
        print("nonzero directions: common exact interior cuts by rank (-inf and 0 implicit):",
              [(r,cuts(p)) for r,p in sorted(seen.items())],flush=True)

print("all direction sets: common exact interior cuts by rank (-inf and 0 implicit):",
      [(r,cuts(p)) for r,p in sorted(seen.items())],flush=True)
print("elapsed",round(monotonic()-start,2))
```
