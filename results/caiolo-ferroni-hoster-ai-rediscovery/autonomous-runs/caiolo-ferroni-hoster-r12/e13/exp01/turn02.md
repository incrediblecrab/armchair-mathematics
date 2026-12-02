```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, factorial, prod
import sympy as s
from sympy.polys.rings import ring

R, q = ring("q", s.QQ)  # q = n-r, unchanged on passage to a factor
O, I = R.zero, R.one
Q, x = q.as_expr(), s.Symbol("x")

@cache
def C(r,k):
    return prod((q+r-i for i in range(k)), start=I).quo_ground(factorial(k))

def aut(D):
    return prod(factorial(m) for m in Counter(D).values())

@cache
def parts(k, lo=1):
    if not k:
        return ((),)
    return tuple((d,)+T for d in range(lo,k+1) for T in parts(k-d,d))

@cache
def venn(r,D):
    # Ordered slots, with all subfamily inequalities, not just pair tests.
    m = len(D)
    masks = sorted((v for v in range(1,1<<m) if v.bit_count()>1),
                   key=int.bit_count, reverse=True)
    ids = [[i for i in range(m) if v>>i&1] for v in masks]
    supers = [[j for j in range(h) if masks[j]&v == v]
              for h,v in enumerate(masks)]
    cap = [r-1-sum(D[i] for i in a) for a in ids]
    left = [r-d for d in D]
    cells = [0]*len(masks)
    weights = Counter()
    def visit(h, used, den):
        if h == len(masks):
            u = used+sum(left)
            weights[u] += factorial(u)//(den*prod(map(factorial,left)))
            return
        a = ids[h]
        hi = min(cap[h]-sum(cells[j] for j in supers[h]), *(left[i] for i in a))
        for z in range(hi+1):
            cells[h] = z
            for i in a: left[i] -= z
            visit(h+1,used+z,den*factorial(z))
            for i in a: left[i] += z
    visit(0,0,1)
    return sum((w*C(r,u) for u,w in weights.items()),O)

@cache
def partitions(D):
    # Partitions of labelled slots, grouped only after taking multiplicities.
    if not D:
        return (((),1),)
    out = Counter()
    d = D[-1]
    for P,w in partitions(D[:-1]):
        out[tuple(sorted(P+((d,),)))] += w
        for i,B in enumerate(P):
            out[tuple(sorted(P[:i]+P[i+1:]+(B+(d,),)))] += w
    return tuple(out.items())

def arbitrary(r,D):
    return prod((C(r,r-d) for d in D),start=I)

def terms(r,P,limit):
    ans = O
    for E in product(*(range(max(B),min(sum(B),limit)+1) for B in P)):
        if sum(E)<=limit:
            ans += ordered(r,tuple(sorted(E)))*prod(
                (spans(e,B) for e,B in zip(E,P)),start=I)
    return ans

@cache
def spans(r,D):
    if sum(D)<r:
        return O
    v = arbitrary(r,D)
    if max(D)==r:
        return v
    return v-sum((w*terms(r,P,r-1) for P,w in partitions(D)),O)

@cache
def ordered(r,D):
    assert sum(D)<r
    if len(D)<=3:
        return venn(r,D)
    # Compress large Venn sums: classify arbitrary input blocks by the
    # components of their join. The discrete slot partition counts precisely
    # the admissible tuples. Component slots here are distinguishable.
    v = arbitrary(r,D)-sum((w*terms(r,P,sum(D)) for P,w in partitions(D)
                              if len(P)<len(D)),O)
    if r<=5:
        assert v==venn(r,D)
    return v

@cache
def flats(r):
    return (((),I),((r,),I))+tuple(
        (D,ordered(r,D).quo_ground(aut(D))) for k in range(1,r) for D in parts(k))

@cache
def below(D):
    if not D: return (((),I),)
    out = defaultdict(lambda: O)
    for B,w in below(D[:-1]):
        for E,v in flats(D[-1]):
            out[tuple(sorted(B+E))] += w*v
    return tuple(out.items())

@cache
def inv(D):
    if not D: return (I,)
    k = sum(D)
    a = [O]*(k+1)
    for B,w in below(D):
        j = k-sum(B)
        if j:
            for i,v in enumerate(inv(B)):
                t = (-1)**(j+1)*w*v
                for h in range(i,i+j+1): a[h] += t
    return tuple(a)

def gamma(r):
    h = [O]*(r+1)
    for B,w in below((r,)):
        j = r-sum(B)
        for i,v in enumerate(inv(B)):
            h[i+j] += (-1)**j*w*v
    assert h.pop()==O and h==h[::-1]
    g = []
    for i in range((r-1)//2+1):
        a = h[i]
        g.append(s.Poly(a.as_expr(),Q,domain=s.QQ))
        for j in range(r-2*i): h[i+j] -= comb(r-1-2*i,j)*a
    assert not any(h)
    return g

def diffs(p,start):
    row = [p.eval(start+k) for k in range(p.degree()+1)]
    assert all(v.is_Integer for v in row)
    row = list(map(int,row))
    out = []
    while row:
        out.append(row[0])
        row = [b-a for a,b in zip(row,row[1:])]
    return out

def tail(p):
    row = diffs(p,0)
    prefix = []
    while not (row[0]>0 and min(row)>=0):
        if row[-1]<=0 or len(prefix)>1000:
            raise ArithmeticError("no positive Newton tail")
        prefix.append(row[0])
        row = [a+b for a,b in zip(row,row[1:])]+row[-1:]
    return prefix,min(row)

def sturm(r,n,G):
    h = s.Poly(sum(p.eval(n-r)*x**i*(1+x)**(r-1-2*i) for i,p in enumerate(G)),x)
    f = h.sqf_part()
    seq = f.sturm()
    def changes(v):
        v = [s.sign(a) for a in v if a]
        return sum(a!=b for a,b in zip(v,v[1:]))
    v = (changes([p.LC()*(-1)**p.degree() for p in seq]),
         changes([p.eval(0) for p in seq]),changes([p.LC() for p in seq]))
    print("specialization",r,n,"H ascending",h.all_coeffs()[::-1],
          "square-free degree",f.degree(),"Sturm(-inf,0,+inf)",v,flush=True)
    return v[0]-v[1]==f.degree()

for r in (5,6,7):
    G = gamma(r)
    a,b,c = G[:3]
    if len(G)==3:
        disc = b*b-4*a*c
    else:
        d = G[3]
        disc = b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
    print("rank",r,"gamma degrees",[p.degree() for p in G],
          "discriminant degree",disc.degree(),flush=True)
    for k in range(3):
        print("n",r+k,"gamma",[p.eval(k) for p in G],"Delta",disc.eval(k),flush=True)
    assert [p.eval(0) for p in G]=={
        5:[1,22,16],6:[1,52,136],7:[1,114,720,272]}[r]
    if r<=6:
        assert [p.eval(1) for p in G]=={5:[120,960,360],6:[720,11498,14424]}[r]
    for D,v in flats(r):
        if D and sum(D)<r:
            uweights = diffs(s.Poly(v.as_expr(),Q),-r)
            assert min(uweights)>=0
            if D==(1,)*(r-1):
                nz = [(u,w) for u,w in enumerate(uweights) if w]
                print("all-line coatom binomial weights; support, first, last",
                      len(nz),nz[:2],nz[-2:],flush=True)
    if r<=6:
        p = disc.shift(-r)
        boxes = p.intervals(eps=s.Rational(1,128))
        print("all real Delta roots in n (interval,multiplicity)",boxes,flush=True)
        probes = {r}
        for (lo,hi),mult in boxes:
            probes.update(range(max(r,int(s.floor(lo))-1),int(s.ceiling(hi))+2))
        print("integer cell probes",[(n,s.sign(p.eval(n))) for n in sorted(probes)],flush=True)
    bad = set()
    for name,p in list(enumerate(G))+[("Delta",disc)]:
        prefix,low = tail(p)
        print(name,"tail starts n",r+len(prefix),"min forward difference",low,
              "prefix min",min(prefix,default=None),flush=True)
        bad.update(r+k for k,v in enumerate(prefix) if v<=0)
    if bad:
        if not all(sturm(r,n,G) for n in sorted(bad)):
            break
    else:
        print("all n >=",r,":",r-1,"distinct negative H* roots",flush=True)
```
