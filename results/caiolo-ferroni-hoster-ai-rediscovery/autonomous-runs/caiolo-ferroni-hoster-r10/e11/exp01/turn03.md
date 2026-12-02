```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import accumulate, combinations, combinations_with_replacement
from math import comb, factorial, isqrt, perm, prod
import sympy as sp

# Disjoint covering planes A=L+a and B. In B plant disjoint long lines
# of prescribed sizes; every uncovered pair is an ordinary line. Take
# the rank-four truncation of the direct sum of the two plane matroids.
# Optimize both over all allowed selections and over cover-breaking ones.
def add(*vv):
    return tuple(map(sum, zip(*vv)))

def times(c, v):
    return tuple(c*x for x in v)

def gamma(low, r):
    g = []
    for j,c in enumerate(low):
        g.append(c-sum(comb(r-1-2*i,j-i)*a for i,a in enumerate(g)))
    return tuple(g)

def weights(n):
    r, d = n-4, (n-5)//2
    f = [factorial(i) for i in range(n+1)]
    rows = []
    words = []
    for a,b in combinations_with_replacement(range(r),2):
        m = [1]*r
        m[-1] += 2
        m[a] += 1
        m[b] += 1
        words.append(tuple(m))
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
                old = pref[i]
                for k in range(d+1):
                    v[k] += c*(old[k]-(old[k-width] if k>=width else 0))
            pref.append(list(accumulate(v)))
        z = list(gamma(v,r))
        for tests,prev,_,_,_ in rows:
            c = 1
            for j,start,k in tests:
                if s[j]-start < k:
                    c = 0
                    break
                c *= comb(s[j]-start,k)
            if c:
                for k in range(d+1):
                    z[k] -= c*prev[k]
        tests = [(i+1,s[i]+1,m[i]-1) for i in range(r) if m[i]>1]
        piv = sorted(n-1-j for i in range(r) for j in range(s[i]+1,s[i+1]))
        assert piv[:2]==[0,1] and len(piv)==4
        rows.append((tests,tuple(z),piv[2],piv[3],24//prod(f[u-1] for u in m)))

    @cache
    def w(l,p):
        v = [0]*(d+1)
        for _,z,j,k,mult in rows:
            if l>=j and p>=k:
                c = (l-1)*(p-l)*(n-p)*perm(l-2,j-2)*perm(p-j-1,k-j-1)*f[n-k-1]*mult
                for i in range(d+1):
                    v[i] += c*z[i]
        return tuple(v)

    @cache
    def plane(p,ls):
        return add(times(2*(comb(p,2)-sum(comb(l,2) for l in ls)),w(2,p)),
                   *(times(l,w(l,p)) for l in ls))

    def unscale(v):
        scale = 24*f[n]
        assert all(x%scale==0 for x in v)
        return tuple(x//scale for x in v)

    return plane,unscale

def separators(n,g):
    if n==14:
        return (Fraction(0),Fraction(-7,1024),Fraction(-11,128),Fraction(-1,2),None)
    x = sp.Symbol("x")
    iv = sp.Poly.from_list(list(g[::-1]),x).intervals(eps=sp.Rational(1,2**72))
    assert len(iv)==len(g)-1 and all(k==1 and b<0 for (a,b),k in iv)
    mids = sorted(Fraction(-(a+b)/2) for (a,b),_ in iv)
    cuts = [Fraction(0)]
    for a,b in zip(mids,mids[1:]):
        p = a*b
        v = isqrt((p.numerator<<128)//p.denominator)
        shift = max(0,v.bit_length()-8)
        v = ((v+(1<<shift)//2)>>shift)<<shift
        cuts.append(Fraction(-v,1<<64))
    return (*cuts,None)

def val(g,i,t):
    if t is None:
        return g[-1]
    a,b = t.as_integer_ratio()
    d = len(g)-1
    return (-1)**i * sum(v*a**j*b**(d-j) for j,v in enumerate(g))

def parts(n,lo=3):
    yield ()
    for z in range(lo,n+1):
        for rest in parts(n-z,z):
            yield (z,*rest)

@cache
def layout(b,ls):
    long = []
    start = 0
    for s in ls:
        long.append(tuple(range(start,start+s)))
        start += s
    lines = long+[k for k in combinations(range(b),2) if not any(set(k)<=set(l) for l in long)]
    through = [tuple(k for k in lines if j in k) for j in range(b)]
    return tuple(lines),through

def select(b,m,ls,ds):
    # Type I: L+j. At most one. Type II: q+a+j, distinct q and j.
    # Type III: K+u, K a B-line, u=q or a; at most one per K.
    # Without I, ALL b type-II slots and all B-line slots are simultaneously
    # attainable: label B by 0,...,b-1, let p be the least odd integer >=b.
    # Put II_j at q_(2j mod p), each pair ij at q_(i+j mod p), and all
    # planted lines at q_p. Removing slots preserves feasibility.
    lines,through = layout(b,ls)
    ii = min(0,ds[2])
    linecost = sum(min(0,ds[len(k)]) for k in lines)
    initial = (b*ii+linecost,-1,())
    best = clear = initial
    for j in range(b):
        # I_j consumes all q-j cross lines. The only possible selected
        # B-line through j is one K at a; it forbids II for every t in K.
        base = ds[m] + (b-1)*ii + linecost-sum(min(0,ds[len(k)]) for k in through[j])
        allowed_j = not any(len(k)==b-1 and j not in k for k in lines)
        for k in ((),*through[j]):
            row = (base + (ds[len(k)]-(len(k)-1)*ii if k else 0),j,k)
            best = min(best,row)
            # Since m>2, a cover must use an L-plane. Apart from A,B,
            # the old covering pairs are exactly L+j, (B\j)+a when
            # B\j is a line. Selecting either keeps that cover intact.
            if allowed_j and not (k and len(k)==b-1):
                clear = min(clear,row)
    return best,clear

def witness(b,m,ls,ds,row):
    _,j,k = row
    p = b+(b%2==0)
    lines,_ = layout(b,ls)
    J = set(range(b))-({j} if j>=0 else set())-set(k)
    ii = [(2*t%p,t) for t in sorted(J) if ds[2]<0]
    iii = [((sum(l)%p if len(l)==2 else p),l) for l in lines if j not in l and ds[len(l)]<0]
    if k:
        iii.append((-1,k))  # -1 is the apex a, not a common-line point
    sig = Counter([m] if j>=0 else [])
    sig[2] += len(ii)
    sig.update(len(l) for _,l in iii)
    assert row[0]==sum(c*ds[s] for s,c in sig.items())
    # Explicit binary-plane feasibility certificate.
    L = (1<<m)-1
    a = 1<<m
    pt = lambda t: 1<<(m+1+t)
    masks = ([L|pt(j)] if j>=0 else []) + [(1<<q)|a|pt(t) for q,t in ii]
    masks += [(a if q==-1 else 1<<q)|sum(pt(t) for t in l) for q,l in iii]
    assert all((u&v).bit_count()<=1 for u,v in combinations(masks,2))
    return dict(sig),(j,ii,iii)

cases = []
profiles = 0
for n in range(14,31):
    plane,unscale = weights(n)
    ug = unscale(times(comb(n,3),plane(3,())))
    assert ug[0]==comb(n-1,4)
    cuts = separators(n,ug)
    refs = [val(ug,i,t) for i,t in enumerate(cuts)]
    assert min(refs)>0
    join = lambda l: plane(l+1,(l,))
    @cache
    def correction(l):
        # Old plane K+u grows, while e+K and the l planes e+u+t vanish.
        return unscale(add(plane(l+2,(l,)),times(-2,join(l)),times(-l,join(2))))
    count = 0
    for b in range(3,n-3):
        m = n-b-2
        p = b+(b%2==0)
        if m<p:
            continue
        for ls in parts(b):
            if ls==(b,) or m<p+bool(ls):
                continue
            lines,_ = layout(b,ls)
            hist = Counter(map(len,lines))
            free = unscale(add(plane(m+1,(m,)),plane(b,ls),times(b+1,join(m)),
                               times(m*b+m+(m+1)*b,join(2)),
                               *(times((m+2)*c,join(s)) for s,c in hist.items())))
            dg = {s:correction(s) for s in {2,m,*hist}}
            for i,t in enumerate(cuts):
                base = val(free,i,t)
                ds = {s:val(g,i,t) for s,g in dg.items()}
                cases.append((Fraction(base,refs[i]),n,b,m,ls,i,t,base,refs[i],ds,free,dg))
            count += 1
    profiles += count
    print("prepared",n,count,flush=True)

weak = [None,None]
weak14 = None
eroded = [0,0]
fails = [0,0]
unrestricted_better = 0
for margin,n,b,m,ls,i,t,base,ref,ds,free,dg in sorted(cases,key=lambda z:z[0]):
    opt = select(b,m,ls,ds)
    unrestricted_better += opt[0][0]<opt[1][0]
    for mode,row in enumerate(opt):
        value = base+row[0]
        ratio = Fraction(value,ref)
        eroded[mode] += row[0]<0
        fails[mode] += value<=0
        newweak = weak[mode] is None or ratio<weak[mode][0]
        new14 = mode==1 and n==14 and (weak14 is None or ratio<weak14[0])
        if newweak or new14 or (value<=0 and fails[mode]<=4):
            sig,sel = witness(b,m,ls,ds,row)
            g = add(free,*(times(c,dg[s]) for s,c in sig.items()))
            assert val(g,i,t)==value
            record = (ratio,n,b,m,ls,i,t,margin,sel,free,g)
            if newweak:
                weak[mode] = record
            if new14:
                weak14 = record
            if value<=0 and fails[mode]<=4:
                print("separator failure, not a hit:",mode,record,flush=True)
print("profiles, tests:",profiles,len(cases),"eroded (all, cover-breaking):",eroded,
      "nonpositive minima:",fails,"strict cost of breaking cover:",unrestricted_better)
print("weakest all:",weak[0])
print("weakest cover-breaking:",weak[1])
print("weakest cover-breaking n=14:",weak14)
```
