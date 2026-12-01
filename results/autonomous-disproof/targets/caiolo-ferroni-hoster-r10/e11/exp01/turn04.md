```python
from fractions import Fraction as Q
from functools import cache
from itertools import accumulate, combinations, combinations_with_replacement
from math import comb, factorial, isqrt, perm, prod
import sympy as sp

# A lower-bound certificate for the SAME extension optimization: retain a
# longest old line L, distinguish every forced ordinary line through e,
# and relax the individual binary-plane conflicts by line/plane capacities.
# Only apply this bound to extensions in which every plane complement spans.
def weights(n):
    r, d = n-4, (n-5)//2
    f = [factorial(i) for i in range(n+1)]
    words = []
    for a,b in combinations_with_replacement(range(r),2):
        m = [1]*r
        m[-1] += 2
        m[a] += 1
        m[b] += 1
        words.append(tuple(m))
    rows = []
    for m in sorted(words):
        s = [0,*accumulate(m)]
        pref = [[1]*(d+1)]
        for j in range(1,r+1):
            v = [0]*(d+1)
            den = 1
            for i in range(j-1,-1,-1):
                u = j-i
                den *= s[j]-s[i]
                c = f[s[j]]//(f[s[i]]*den)
                if u%2==0:
                    c = -c
                width = u+(j<r)
                z = pref[i]
                for k in range(d+1):
                    v[k] += c*(z[k]-(z[k-width] if k>=width else 0))
            pref.append(list(accumulate(v)))
        g = []
        for j,c in enumerate(v):
            g.append(c-sum(comb(r-1-2*i,j-i)*a for i,a in enumerate(g)))
        for tests,prev,_,_,_ in rows:
            c = 1
            for j,start,k in tests:
                if s[j]-start < k:
                    c = 0
                    break
                c *= comb(s[j]-start,k)
            if c:
                for k in range(d+1):
                    g[k] -= c*prev[k]
        tests = [(i+1,s[i]+1,m[i]-1) for i in range(r) if m[i]>1]
        piv = sorted(n-1-j for i in range(r) for j in range(s[i]+1,s[i+1]))
        assert piv[:2]==[0,1] and len(piv)==4
        rows.append((tests,tuple(g),piv[2],piv[3],24//prod(f[z-1] for z in m)))

    # Weight includes the l choices of a point on one line-plane incidence.
    W = {}
    for l in range(2,n-4):
        for p in range(l+1,n-3):
            g = [0]*(d+1)
            for _,z,j,k,mult in rows:
                if l>=j and p>=k:
                    c = l*(l-1)*(p-l)*(n-p)*perm(l-2,j-2)*perm(p-j-1,k-j-1)*f[n-k-1]*mult
                    for i in range(d+1):
                        g[i] += c*z[i]
            W[l,p] = tuple(g)
    scale = 24*f[n]
    u = [3*comb(n,3)*a for a in W[2,3]]
    assert all(a%scale==0 for a in u)
    ug = tuple(a//scale for a in u)
    assert ug[0]==comb(n-1,4)
    return W,ug,scale

def cuts(n,g):
    if n==14:
        return (Q(0),Q(-7,1024),Q(-11,128),Q(-1,2),None)
    x = sp.Symbol("x")
    iv = sp.Poly.from_list(list(g[::-1]),x).intervals(eps=sp.Rational(1,2**72))
    assert len(iv)==len(g)-1 and all(k==1 and b<0 for (a,b),k in iv)
    mids = sorted(Q(-(a+b)/2) for (a,b),_ in iv)
    out = [Q(0)]
    for a,b in zip(mids,mids[1:]):
        z = a*b
        v = isqrt((z.numerator<<128)//z.denominator)
        shift = max(0,v.bit_length()-8)
        out.append(Q(-(((v+(1<<shift)//2)>>shift)<<shift),1<<64))
    return (*out,None)

def val(g,i,t):
    if t is None:
        return g[-1]
    a,b = t.as_integer_ratio()
    return (-1)**i*sum(c*a**j*b**(len(g)-1-j) for j,c in enumerate(g))

def line_bounds(n,W):
    # For a k-point line K, the sets H\K over H containing K partition
    # n-k points. A part s costs W[k,k+s], and s <= n-4-k.
    @cache
    def exact(k,z,h):
        if h==0:
            return 0 if z==0 else None
        cap = n-4-k
        if not h<=z<=cap*h:
            return None
        return min(W[k,k+s]+exact(k,z-s,h-1)
                   for s in range(max(1,z-(h-1)*cap),min(cap,z-h+1)+1))
    @cache
    def anyparts(k,z):
        return min(x for h in range(z+1) if (x:=exact(k,z,h)) is not None)
    @cache
    def bigpart(k,b):
        # A specified set of b exterior points occurs in one part.
        return min((W[k,k+s]+anyparts(k,n-k-s)
                    for s in range(b,n-4-k+1)),default=None)
    @cache
    def disjoint(k,m):
        # Disjoint from L: coplanar (one part contains L) or skew
        # (each part meets L at most once, so at least m parts).
        opts = [bigpart(k,m)]
        opts.extend(exact(k,n-k,h) for h in range(m,n-k+1))
        return min(v for v in opts if v is not None)
    return anyparts,bigpart,disjoint

def lower(n,m,ops):
    anyparts,bigpart,disjoint = ops
    out = n-m
    root = anyparts(m,out)
    # A line meeting L in one point contains m-1 other L-points
    # in a single plane through it. Distinct from L and never longer.
    meet = {k:c for k in range(2,min(m,out+1)+1)
            if (c:=bigpart(k,m-1)) is not None}
    avoid = {k:disjoint(k,m) for k in range(2,min(m,out)+1)}
    # e lies on no old line. Choose L old also in the all-ordinary case.
    # Pay first for the m crossing and out-1 noncrossing ordinary e-lines.
    forced = root+m*meet[2]+(out-1)*avoid[2]
    cross = m*out-m
    outer = comb(out,2)-(out-1)
    # Charge alpha per crossing pair, beta per remaining outside pair.
    # These charges need not be positive. Each line's cost dominates
    # its charges. Optimize the resulting two-variable LP over Q exactly.
    bmax = min(Q(c,comb(k,2)) for k,c in avoid.items())
    pieces = [(Q(c,k-1),Q(k-2,2)) for k,c in meet.items()]
    beta = {bmax}
    for (a,s),(b,t) in combinations(pieces,2):
        x = (a-b)/(s-t)
        if x<=bmax:
            beta.add(x)
    return forced+max(outer*x+cross*min(a-s*x for a,s in pieces) for x in beta)

total = passed = 0
weak = None
failtypes = []
for n in range(14,31):
    W,ug,scale = weights(n)
    cs = cuts(n,ug)
    failures = []
    good_m = set(range(2,n-4))
    for i,t in enumerate(cs):
        A = {key:val(g,i,t) for key,g in W.items()}
        ref = scale*val(ug,i,t)
        assert ref>0
        ops = line_bounds(n,A)
        for m in range(2,n-4):
            bound = lower(n,m,ops)
            ratio = Q(bound,ref)
            row = (ratio,n,m,i,t)
            total += 1
            passed += ratio>0
            if weak is None or ratio<weak[0]:
                weak = row
            if ratio<=0:
                failures.append((m,i))
                good_m.discard(m)
                failtypes.append(row)
    print("n",n,"certified longest-line sizes",sorted(good_m),
          "unresolved (m,cut index)",failures[:12],"count",len(failures),flush=True)
print("strictly positive lower bounds / all:",passed,total)
print("weakest normalized bound (NOT an attained minimum):",weak)
print("earliest unresolved cases:",[(n,m,i,t) for _,n,m,i,t in failtypes[:12]])
```
