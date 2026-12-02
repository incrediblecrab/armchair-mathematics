```python
from functools import cache
from itertools import accumulate, combinations_with_replacement
from math import comb, sqrt
from fractions import Fraction
import numpy as np

# Test a stronger certificate for the SAME colorings: start with a full triangle,
# add the other full points, then add all thin points. Only the pencil through
# the newly colored point changes. Bound each increment by a finite convex hull.
def negJ(d, terms, mono=False):
    a = [0]*(d+2)
    a[d] = int(mono)
    for c,h,j in terms:
        for i,v in enumerate(h):
            a[i] -= c*v
            a[i+j+1] += c*v
    return tuple(accumulate(a[:-1]))

def engine(q):
    @cache
    def G(n,i):
        if not 0 <= i <= n: return 0
        if i in (0,n): return 1
        return G(n-1,i-1)+q**i*G(n-1,i)

    @cache
    def aff(k):
        return negJ(k+1, [(1,(1,),k+1)]+[
            (G(k,i)*q**(k-i),aff(i),k-i) for i in range(k)])

    @cache
    def subs(k,i,a,b):
        if not a:
            return [(b,1)] if i==0 and b>=2 else []
        s = q**(k-i)
        return [(v,h*G(k,i)) for v,h in (
            (b,1),(1,b*(s-1)),(0,(q+1-b)*(s-1)+(s-1)*(s-q)))
            if h and a+v>=2]

    @cache
    def line(k,a,b):
        terms = [(1,(1,),k+2),(b,aff(0),k+1)]
        for i in range(k+1):
            terms.append((a*G(k,i)*q**(k-i),aff(i),k+1-i))
            if i<k:
                terms.extend((c,line(i,a,v),k-i) for v,c in subs(k,i,a,b))
        return negJ(k+2,terms)

    @cache
    def high(d):
        return negJ(d,[(G(d,i),high(d-i),i) for i in range(1,d+1)],True)

    @cache
    def suffix(d,p):
        return negJ(d+3-p,[(G(d,i)*q**((3-p)*(d-i)),high(d-i),i+3-p)
                            for i in range(d+1)],True)

    def features(r):
        m = r-3
        @cache
        def H(kind,a=0,b=0):
            if kind=='B': terms = [(1,(1,),suffix(m,0))]
            if kind=='T': terms = [(1,aff(0),suffix(m,1))]
            if kind=='F': terms = [(G(m,i)*q**(m-i),aff(i),suffix(m-i,1))
                                   for i in range(m+1)]
            if kind=='L': terms = [(c,line(i,a,v),suffix(m-i,2)) for i in range(m+1)
                                   for v,c in subs(m,i,a,b)]
            out = [0]*(r+1)
            for c,h,s in terms:
                for i,u in enumerate(h):
                    for j,v in enumerate(s):
                        out[i+j] += (-1)**r*c*u*v
            return tuple(out)
        return H
    return features

def mix(*terms):
    return tuple(sum(c*h[j] for c,h in terms) for j in range(len(terms[0][1])))

def gamma(h):
    n = len(h)-2
    assert h[-1]==0 and h[:-1]==h[:-1][::-1]
    g = []
    for j in range(n//2+1):
        g.append(h[j]-sum(v*comb(n-2*i,j-i) for i,v in enumerate(g)))
    return tuple(g)

def hull(q,H):
    L = lambda a,b:H('L',a,b)
    delta = lambda a,b,c,d:mix((1,L(a,b)),(-1,L(c,d)))
    base = gamma(mix((1,H('B')),(3,H('F')),(3,L(2,0))))
    vertices = {base:"triangle"}
    def add(kind,slopes,seeds):
        for seed in seeds:
            for j in range(len(slopes)):
                v = mix((1,H(kind)),(q+1-len(seed),slopes[j]),
                        *((1,slopes[i]) for i in seed))
                vertices.setdefault(gamma(v), (kind,seed,j))

    # With no thin points the line feature is zero for a<2 and affine in a
    # for a>=2. Pencil slots see respectively 0, 1, or >=2 older full points.
    full = [L(0,0),L(2,0),delta(3,0,2,0)]
    add('F',full,[(1,1,1),(2,1),(2,2)])

    # For thin insertion the six old line categories (a,b) are:
    # (0,0), (0,1), (0,>=2), (1,0), (1,>=1), (>=2,any).
    # In the last category all projected-line lifts span, so the feature is
    # affine in a,b. At a=1,b>=1, the spanning child kernels contribute one
    # zero map and b*(s-1) rank-one maps, hence the feature is affine in b.
    thin = [delta(0,1,0,0),delta(0,2,0,1),delta(0,3,0,2),
            delta(1,1,1,0),delta(1,2,1,1),delta(2,1,2,0)]
    # The old full set spans: either there are three singly occupied pencil
    # lines or one multiply occupied line and another occupied line. Reserve
    # these slots. The remaining slots form a mixture of pure categories.
    seeds = list(combinations_with_replacement((3,4),3))+[(5,j) for j in (3,4,5)]
    add('T',thin,seeds)
    return vertices

def sign_at_minus(g,z):
    a,b = z.numerator,z.denominator
    return sum(v*(-a)**i*b**(len(g)-1-i) for i,v in enumerate(g))

def separators(vertices):
    # Floating roots ONLY propose rational separators. A successful result
    # requires the exact alternating integer signs for EVERY generator.
    d = len(next(iter(vertices)))-1
    rows = []
    for g,name in vertices.items():
        if min(g)<=0:
            return None,('nonpositive coefficient',name)
        arr = [(-1)**i*(v/max(g)) for i,v in enumerate(g)]
        roots = np.roots(arr[::-1])
        if any(abs(z.imag)>1.e-7*(1+abs(z.real)) or z.real<=0 for z in roots):
            return None,('no proposal from vertex',name)
        rows.append((sorted(z.real for z in roots),name))
    zs = []
    for i in range(d-1):
        l,ln = max(((u[i],name) for u,name in rows),key=lambda p:p[0])
        h,hn = min(((u[i+1],name) for u,name in rows),key=lambda p:p[0])
        if l>=h:
            return None,('no common window proposed',i,ln,hn)
        mid = Fraction(float(sqrt(l*h)))
        for den in (1,2,4,8,16,64,256,4096,10**8,10**15):
            z = mid.limit_denominator(den)
            if z>0 and (not zs or z>zs[-1]) and all(
                    (-1)**(i+1)*sign_at_minus(g,z)>0 for g in vertices):
                zs.append(z)
                break
        else:
            return None,('exact sign check did not pass',i)
    return tuple(zs),None

for q in (2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,31,32,49,61,97,125,251,1024):
    calc = engine(q)
    ok,examples,fail = [],{},{}
    for r in range(6,13):
        H = calc(r)
        if r==6 and q in (2,3):
            if q==2:
                coeff = mix((1,H('B')),(6,H('F')),(3,H('L',2,0)),(4,H('L',3,0)))
                assert gamma(coeff)==(19530,133820,106838)
            else:
                coeff = mix((1,H('B')),(9,H('F')),(12,H('L',3,0)))
                assert gamma(coeff)==(8053760,24127885,10445928)
        V = hull(q,H)
        sep,why = separators(V)
        if sep is not None:
            ok.append(r)
            if r in (6,7,12):
                examples[r] = tuple(map(str,sep))
        else:
            fail[r] = why
        if r==6:
            # Alternating signs with 5A/4 in place of A imply 4AC/B^2<4/5.
            stronger,_ = separators({(5*a,4*b,4*c):name for (a,b,c),name in V.items()})
    print("q",q,"ranks certified for EVERY coloring",ok,"rank-6 R<4/5 separator",
          None if stronger is None else str(stronger[0]),"example separators for -t",examples,
          "first unresolved",next(iter(fail.items()),None),flush=True)
```
