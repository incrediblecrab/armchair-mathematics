```python
from collections import Counter
from functools import lru_cache
from math import comb, factorial, gcd, lcm
from time import monotonic
import sympy as s
from sympy.polys.euclidtools import dup_discriminant

# Exhaust all ordered multiplicities, without a cap on individual parts.
# Test each actual prefix and its pair extension over the whole real z-axis.
t,z = s.symbols("t z")
start = monotonic()

@lru_cache(None)
def mon(e,r):
    if not r:
        return {e:1}
    if not any(e):
        return {}
    j = next(i for i,v in enumerate(e) if v)
    v = list(e)
    v[j] -= 1
    g = Counter()
    for k,c in mon(tuple(v),r).items():
        h = list(k)
        h[j] += 1
        g[tuple(h)] += c
    for i in range(3):
        v[i] += int(i!=j)
    g.update(mon(tuple(v),r-1))
    return dict(g)

@lru_cache(None)
def F(p):
    if not p:
        return {(1,0,0):1}
    out = Counter()
    for e,a in F(p[:-1]).items():
        for k,b in mon(e,p[-1]).items():
            out[k] += a*b
    return dict(out)

def compositions(n):
    if n==0:
        yield ()
    for k in range(1,n+1):
        for p in compositions(n-k):
            yield (k,)+p

# Independent literal tree check. Trees are nested tuples; children are
# ordered and equal labels are indistinguishable. A newest leaf is appended
# on the right, and coincident final plane trees are counted only once.
def grow(tree,a):
    b,ch = tree
    yield b,ch+((a,()),)
    for i,c in enumerate(ch):
        for d in grow(c,a):
            yield b,ch[:i]+(d,)+ch[i+1:]

def sig(tree,parity=0):
    a = [0,0,0]
    a[2 if len(tree[1])%2 else parity] = 1
    for c in tree[1]:
        a = [u+v for u,v in zip(a,sig(c,1-parity))]
    return tuple(a)

for n in range(7):
    for p in compositions(n):
        trees = {(0,())}
        for a,r in enumerate(p,1):
            for _ in range(r):
                trees = {h for g in trees for h in grow(g,a)}
        assert Counter(sig(g) for g in trees)==F(p)
print("literal plane-tree histograms agree for all |M| <= 6",flush=True)

def prim(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    g = gcd(*a)
    return [v//g for v in a]

@lru_cache(None)
def sturm(coeff):
    a = prim(list(coeff))
    d = len(a)-1
    b = prim([i*a[i] for i in range(1,len(a))])
    signs = []
    while a:
        signs.append((a[-1]*(-1)**(len(a)-1),a[-1]))
        if not b:
            break
        r = a[:]
        while len(r)>=len(b):
            off = len(r)-len(b)
            g = gcd(r[-1],b[-1])
            u,v = abs(b[-1])//g,(r[-1]//g)*(1 if b[-1]>0 else -1)
            r = [u*w for w in r]
            for i,c in enumerate(b):
                r[off+i] -= v*c
            r = prim(r)
        a,b = b,[-c for c in r]
    def var(L):
        return sum((u>0)!=(v>0) for u,v in zip(L,L[1:]))
    return d,d-len(a)+1,*(var(L) for L in zip(*signs))

try:
    from flint import fmpz_poly
    def disc(a):
        p = fmpz_poly(a)
        return (-1)**((len(a)-1)*(len(a)-2)//2)*int(p.resultant(p.derivative()))
    assert disc([2,3,1])==1
except (ImportError,AttributeError):
    def disc(a):
        return int(dup_discriminant([s.ZZ(c) for c in reversed(a)],s.ZZ))

def discpoly(ev,d):
    m = d*(d-1)
    left = -(m//2)
    a = [disc(ev(left+i)) for i in range(m+1)]
    newton = []
    for k in range(m+1):
        v,r = divmod(a[0],factorial(k))
        assert not r
        newton.append(v)
        a = [v-u for u,v in zip(a,a[1:])]
    h = [newton[-1]]
    for k in range(m-1,-1,-1):
        v = -left-k
        h = [newton[k]+v*h[0]]+[u+v*w for u,w in zip(h,h[1:])]+[h[-1]]
    j = left+m+1
    assert sum(c*j**k for k,c in enumerate(h))==disc(ev(j))
    return prim(h)

@lru_cache(None)
def bscale(d):
    L = lcm(*(comb(d,k) for k in range(d+1)))
    return [L//comb(d,k) for k in range(d+1)]

def one_chart(h):
    d = len(h)-1
    a = [c*v for c,v in zip(h,bscale(d))]
    b = []
    while a:
        b.append(a[0])
        a = [x+y for x,y in zip(a,a[1:])]
    work = [(b,0)]
    while work:
        a,depth = work.pop()
        if a[0]<=0 or a[-1]<=0 or depth>=20:
            return False
        if min(a)>=0:
            continue
        left,right = [],[]
        for j in range(d+1):
            left.append(a[0]<<(d-j))
            right.append(a[-1]<<(d-j))
            a = [x+y for x,y in zip(a,a[1:])]
        work.extend(((left,depth+1),(right[::-1],depth+1)))
    return True

def zero_free(h):
    if not h or not h[0]:
        return False
    if h[0]<0:
        h = [-c for c in h]
    hm = [c*(-1)**k for k,c in enumerate(h)]
    return all(one_chart(a) for a in (h,hm,h[::-1],hm[::-1]))

@lru_cache(None)
def check(terms):
    d = max(j for (i,j,k),v in terms)
    a = [[0]*(d-j+1) for j in range(d+1)]
    rows = {}
    for (i,j,k),c in terms:
        a[j][k] = c
        rows.setdefault(i,[0]*(d-i+1))[j] = c
    assert a[-1]==[1]
    def ev(v):
        def horner(h):
            u = 0
            for c in reversed(h):
                u = v*u+c
            return u
        return [horner(h) for h in a]
    rd = rr = rep = 0
    rowbad = []
    for i,h in sorted(rows.items()):
        deg,sq,lo,hi = sturm(tuple(h))
        rd += deg
        rr += lo-hi
        rep += deg-sq
        if lo-hi<sq:
            rowbad.append((i,h,sq,lo,hi))
    cuts = []
    sf = d
    if d:
        h = discpoly(ev,d)
        if not h:
            f = s.Poly.from_list(ev(z)[::-1],t).sqf_part()
            assert f.LC()==1
            sf = f.degree()
            h = prim([int(c) for c in reversed(s.Poly(f.discriminant(),z).all_coeffs())])
            ev = lambda v:list(reversed(s.Poly(f.as_expr().subs(z,v),t).all_coeffs()))
        if not zero_free(h):
            delta = s.Poly.from_list(h[::-1],z).sqf_part()
            eps = s.Rational(1,8)
            while True:
                cuts = [ab for ab,m in delta.intervals(eps=eps)] if delta.degree() else []
                if all(a[1]<b[0] for a,b in zip(cuts,cuts[1:])):
                    break
                eps /= 4
    samples = ([cuts[0][0]-1]+[(a[1]+b[0])/2 for a,b in zip(cuts,cuts[1:])]
               +[cuts[-1][1]+1]) if cuts else [0]
    bad = None
    for v in samples:
        h = s.Poly.from_list(ev(v)[::-1],t).clear_denoms(convert=True)[1]
        deg,sq,lo,hi = sturm(tuple(int(c) for c in reversed(h.all_coeffs())))
        assert deg==sq==sf
        if lo-hi<sq:
            bad = (v,h.all_coeffs(),sq,lo,hi)
            break
    return len(cuts),len(rows),rd,rr,rep,bad,rowbad

def test(p):
    odd = sum(p)%2
    terms = []
    for e,c in F(p).items():
        assert tuple(u%2 for u in e)==(1-odd,odd,odd)
        terms.append((tuple(u//2 for u in e),c))
    return check(tuple(sorted(terms)))

tot = [Counter(),Counter()]
both = Counter()
seen = set()
completed = -1
for n in range(14):
    for p in compositions(n):
        b,a = test(p),test(p+(2,))
        both[n%2,b[-2] is None,a[-2] is None] += 1
        for j,(obj,res) in enumerate(((p,b),(p+(2,),a))):
            cuts,rows,degs,roots,reps,bad,rowbad = res
            tot[j].update(dict(profiles=1,real_discriminant_cuts=cuts,rows=rows,
                               row_degree_sum=degs,distinct_real_row_roots=roots,
                               excess_multiplicities=reps))
            if bad is not None and obj not in seen:
                seen.add(obj)
                print("ACTUAL STABILITY FAILURE",obj,bad,flush=True)
                for tail in [(),(1,),(2,),(3,),(1,2),(2,1),(2,2)]:
                    result = test(obj+tail)
                    print("extension rows",obj+tail,result[1:5],"bad rows",result[-1],flush=True)
            if rowbad:
                print("CONJECTURE COUNTEREXAMPLE, ascending row coefficients",obj,rowbad,flush=True)
    completed = n
    print("complete through",n,"unique pencils",check.cache_info().currsize,
          "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>110:
        break
print("complete prefix size bound",completed,"before / after totals",*[dict(r) for r in tot])
print("prefix parity / stable before / stable after:",dict(both))
```
