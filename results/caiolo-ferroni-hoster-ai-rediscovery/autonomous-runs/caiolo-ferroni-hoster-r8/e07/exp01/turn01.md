```python
from collections import Counter
from functools import cache
from itertools import product, combinations_with_replacement
from math import prod
import sympy as sp

x = sp.Symbol("x")

@cache
def gauss(q, n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gauss(q,n-1,k-1) + q**k * gauss(q,n-1,k)

@cache
def geometry(q, concurrent):
    pts = [v for v in product(range(q), repeat=3)
           if any(v) and next(c for c in v if c) == 1]
    def plane(n):
        return sum(1 << i for i,v in enumerate(pts)
                   if sum(a*b for a,b in zip(n,v)) % q == 0)
    marks = list(map(plane, [(1,0,0), (0,1,0),
                            (1,1,0) if concurrent else (0,0,1)]))
    spaces = {0:0, (1 << len(pts))-1:3}
    spaces.update({1 << i:1 for i in range(len(pts))})
    spaces.update({plane(n):2 for n in pts})
    typ = {L:(l, sum(1 << i for i,D in enumerate(marks) if L & D == L))
           for L,l in spaces.items()}
    trans = {}
    for L,s in typ.items():
        row = Counter(t for U,t in typ.items() if L & U == L)
        if s in trans:
            assert trans[s] == row
        else:
            trans[s] = row
    return pts, spaces, typ, trans

def weight(q, n, a, b, m, marked):
    v = q**(m*b)
    if marked and a == 0 and b > 0:
        v -= q**((m-1)*b)
    return gauss(q,n-a,b)*v

def grouped(q, concurrent, dims, ids):
    _,_,_,trans = geometry(q, concurrent)
    r = 3 + sum(dims)
    # From Thm 4.9, H(1) <= 2^r times the number of maximal flags.
    # Each flag is realized by an ordered sequence of ground elements.
    points = q*q + q + 1 + sum(q*q*(q**n-1) for n in dims)
    k = (1 + points.bit_length())*r + 1
    base = 1 << k
    geom = [((-1)**d)*((base**(d+1)-1)//(base-1)) for d in range(r+1)]
    R = [(-base)**d for d in range(r+1)]
    states = sorted(product(*(range(n+1) for n in dims)), reverse=True)
    total = {a:sum(a) for a in states}
    @cache
    def extensions(t, a):
        l,mask = t
        opts = [[(j, weight(q,n,i,j-i,3-l,mask & (1<<h)))
                 for j in range(i,n+1)] for n,i,h in zip(dims,a,ids)]
        return [(tuple(v[0] for v in w), prod(v[1] for v in w))
                for w in product(*opts)]
    H = {}
    for s in sorted(trans, reverse=True):
        l,_ = s
        for a in states:
            rank = l + total[a]
            val = R[r-rank]
            for t,nt in trans[s].items():
                dt = t[0]-l
                for c,nc in extensions(t,a):
                    d = dt + total[c]-total[a]
                    if d:
                        val -= nt*nc*geom[d]*H[t,c]
            H[s,a] = val
    val = H[(0,7),(0,)*len(dims)]
    assert 0 < val < base**r
    h = tuple((val >> (i*k)) & (base-1) for i in range(r))
    assert h == h[::-1] and min(h) > 0
    extensions.cache_clear()
    return h

def literal_binary(concurrent):
    pts,spaces,typ,_ = geometry(2,concurrent)
    marks = [1,2,3 if concurrent else 4]
    ground = list(range(1,8)) + [(1<<(3+i)) | t for i,n in enumerate(marks)
                                 for t in range(8) if (t&n).bit_count()%2]
    levels = [{frozenset([0])}]
    for j in range(6):
        levels.append({W | frozenset(v^e for v in W)
                       for W in levels[-1] for e in ground if e not in W})
    def encode(v):
        return sum(t << i for i,t in enumerate(v))
    flats = []
    for j,lev in enumerate(levels):
        for W in lev:
            L = sum(1 << i for i,v in enumerate(pts) if encode(v) in W)
            a = tuple(int(any(v & (1<<(3+i)) for v in W)) for i in range(3))
            assert spaces[L] + sum(a) == j
            flats.append((sum(1 << v for v in W),L,a,j))
    H = {}
    for F,L,a,j in reversed(flats):
        observed = Counter()
        p = [0]*(7-j)
        p[-1] = (-1)**(6-j)
        for G,U,c,jj in flats:
            if F & G != F:
                continue
            observed[U,c] += 1
            if G != F:
                d = jj-j
                for v,coef in enumerate(H[G]):
                    for z in range(v,v+d+1):
                        p[z] -= (-1)**d * coef
        expected = {}
        for U,(l,mask) in typ.items():
            if L & U != L:
                continue
            for c in product(*(range(i,2) for i in a)):
                expected[U,c] = prod(weight(2,1,i,k-i,3-l,mask & (1<<h))
                                     for h,(i,k) in enumerate(zip(a,c)))
        assert observed == expected
        if j != 6:
            assert p.pop() == 0
        H[F] = tuple(p)
    return tuple(map(len,levels)), H[1]

def sturm(h):
    p = sp.Poly.from_list(h[::-1], x, domain=sp.ZZ)
    a = p.sqf_part()
    seq = [a,a.diff()]
    while not seq[-1].is_zero:
        b = seq[-1]
        c = -seq[-2].prem(b if b.LC() > 0 else -b)
        if c.is_zero:
            break
        seq.append(c.primitive()[1])
    def var(values):
        s = [int(sp.sign(v)) for v in values if v]
        return sum(u != v for u,v in zip(s,s[1:]))
    return (a.degree(), var([g.LC()*(-1)**g.degree() for g in seq]),
            var([g.TC() for g in seq]))

def gap(h):
    p = sp.Poly.from_list([v*(-1)**i for i,v in enumerate(h)][::-1], x)
    iv = p.intervals(eps=sp.Rational(1,10**10))
    if any(m > 1 for ab,m in iv):
        return (sp.Integer(1),)*2
    roots = [ab for ab,m in iv]
    assert len(roots) == len(h)-1 and roots[0][0] > 0
    return (min(b[0]/a[1] for a,b in zip(roots,roots[1:])),
            min(b[1]/a[0] for a,b in zip(roots,roots[1:])))

for C in (True,False):
    counts,h = literal_binary(C)
    assert h == grouped(2,C,(1,1,1),(0,1,2))
    print("literal", "concurrent" if C else "independent",
          "flats by rank",counts,"H ascending",h,"Sturm",sturm(h),flush=True)

models = [(d,(0,1,2)) for d in combinations_with_replacement((1,2,3),3)]
models += [((1,)*4,(0,0,1,2)), ((1,)*5,(0,0,1,1,2)),
           ((1,)*6,(0,0,1,1,2,2)), ((1,)*7,(0,0,0,0,0,1,2)),
           ((2,)*4,(0,0,1,2)), ((3,)*4,(0,0,1,2)),
           ((3,3,1,1,2),(0,0,1,1,2))]
for q in (2,3,5):
    tally = Counter()
    best = None
    for dims,ids in models:
        gaps,hs = [],[]
        for C in (True,False):
            h = grouped(q,C,dims,ids)
            cert = sturm(h)
            if cert[1]-cert[2] != cert[0]:
                print("HIT",q,C,dims,ids,h,cert,flush=True)
                raise SystemExit
            assert cert == (len(h)-1,len(h)-1,0)
            g = gap(h)
            gaps.append(g)
            hs.append(h)
            if best is None or g[1] < best[0]:
                best = (g[1],dims,ids,C,g)
        gc,gi = gaps
        key = ("equal polynomial" if hs[0] == hs[1] else
               "concurrent narrower" if gc[1] < gi[0] else
               "independent narrower" if gi[1] < gc[0] else "gap unresolved")
        tally["three" if len(ids)==3 else "repeats",key] += 1
        if dims == (1,1,1) or dims == (3,)*4:
            print("pair",q,dims,ids,"H_ind-H_con",
                  tuple(b-a for a,b in zip(*hs)),
                  "min ratio con/ind",*[float(g[1]) for g in gaps],flush=True)
    print("q",q,"certified polynomials",2*len(models),"gap comparisons",dict(tally),
          "closest (dims,ids,concurrent,ratio brackets)",best[1:],flush=True)
```
