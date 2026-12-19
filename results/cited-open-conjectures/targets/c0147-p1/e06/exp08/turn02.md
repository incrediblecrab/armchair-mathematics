```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import accumulate, permutations, product
from math import factorial, prod
from time import monotonic

@cache
def signed_perms(L):
    return [(p, (-1)**sum(x > y for i,x in enumerate(p) for y in p[i+1:]))
            for p in permutations(range(L))]

def test(mu, lam, k):
    L, n = len(lam), sum(mu)
    assert sum(lam) == n
    @cache
    def pref(x):
        return tuple(accumulate(x))
    def dom(x,y):
        return len(x) <= len(y) and all(a >= b for a,b in zip(pref(x),pref(y)))
    hi, lo = pref(mu+(0,)*(L-len(mu))), pref(lam)
    I = []
    def visit(i,s,last,x):
        if i == L:
            assert s == n
            I.append(tuple(filter(None,x)))
            return
        for a in range(min(last,hi[i]-s), max(0,lo[i]-s)-1,-1):
            visit(i+1,s+a,a,x+(a,))
    visit(0,0,mu[0],())
    cuts = Counter(sum(v[:3]) for v in I)
    assert set(cuts) == {lo[2],lo[2]+1} and hi[2] == lo[2]+1

    @cache
    def heights(x):
        return tuple(sum(a>=j for a in x) for j in range(1,x[0]+1)) if x else ()
    cell = [a-j+k*(heights(mu)[j-1]-i)
            for i,a in enumerate(mu) for j in range(1,a+1)]
    D = sum(cell)-n
    h = D//2
    # HHL normalized monomial positivity and principal specialization at 1^L
    # bound the absolute coefficient of either side of the signed alternant.
    bound = factorial(L)*prod(j+k*(L-i) for i,a in enumerate(mu) for j in range(a))
    width = bound.bit_length()+2
    B = 1<<width
    bits = width*(h+1)
    mask = (1<<bits)-1

    def factors(count):
        return tuple(e for e,m in count.items() for _ in range(m)), tuple(
            e for e,m in count.items() for _ in range(-m))
    def scale(a, fs):
        a &= mask
        for e in fs[0]:
            if e<=h:
                a = (a-(a<<(width*e)))&mask
        for e in fs[1]:
            j = width*e
            while j<bits:
                a = (a+(a<<j))&mask
                j *= 2
        return a

    @cache
    def preds(y,r,l):
        out = []
        def rec(i,left,z):
            if i==len(y):
                if not left:
                    out.append(tuple(filter(None,z)))
                return
            nxt = y[i+1] if i+1<len(y) else 0
            low = max(0,left-nxt,y[i] if i>=l else 0)
            for take in range(low,min(left,y[i]-nxt)+1):
                rec(i+1,left-take,z+(y[i]-take,))
        rec(0,r,())
        return out

    @cache
    def psi(y,z):
        f = Counter()
        hy,hz = heights(y),heights(z)
        for i,a in enumerate(z):
            if y[i] != a:
                for j in range(1,a+1):
                    if hy[j-1] == hz[j-1]:
                        kl = k*(hz[j-1]-1-i)
                        u,v = a-j+kl,y[i]-j+kl
                        f[u+k] += 1
                        f[v+1] += 1
                        f[u+1] -= 1
                        f[v+k] -= 1
        fs = factors(f)
        at2 = Fraction(prod((1<<e)-1 for e in fs[0]),
                       prod((1<<e)-1 for e in fs[1]))
        return fs,at2

    @cache
    def K(y,w):
        if y == w: return 1
        if not dom(y,w): return 0
        return sum(K(z,w[:-1]) for z in preds(y,w[-1],len(w)-1))
    @cache
    def M(y,w):
        if y == w: return 1,1
        v,t = 0,0
        for z in preds(y,w[-1],len(w)-1):
            if dom(z,w[:-1]):
                b,c = M(z,w[:-1])
                fs,u = psi(y,z)
                v += scale(b,fs)
                t += u*c
        return v&mask,t

    mon = {v:M(mu,v) for v in I}
    sch = []
    for i,v in enumerate(I):
        a = mon[v][0]
        for j in range(i):
            if dom(I[j],v):
                a -= K(I[j],v)*sch[j]
        sch.append(a&mask)

    col = Counter()
    for p,s in signed_perms(L):
        w = [a+p[i]-i for i,a in enumerate(lam)]
        if min(w)>=0:
            w = tuple(sorted(filter(None,w),reverse=True))
            if w in mon:
                col[w] += s
    plus = sum(c*mon[w][0] for w,c in col.items() if c>0)
    minus = sum(-c*mon[w][0] for w,c in col.items() if c<0)
    assert (plus-minus)&mask == sch[-1]

    f = Counter(cell)
    f[1] -= n
    nf = factors(f)
    def digits(a,num):
        a = scale(a,nf)
        out = []
        for _ in range(num):
            v = a&(B-1)
            if v>=B//2: v -= B
            out.append(v)
            a = (a-v)>>width
        return out
    half = digits(sch[-1],h+1)
    full = half+(half[::-1] if D%2 else half[-2::-1])
    val = sum(v<<i for i,v in enumerate(full))
    direct = prod((1<<e)-1 for e in cell)*sum(c*mon[w][1] for w,c in col.items())
    assert val == direct
    supp = [i for i,v in enumerate(full) if v]
    bad = [(i,v) for i,v in enumerate(full) if v<0]
    early = supp[0] if supp else None
    signed = (digits(plus,early+1)[-1],digits(minus,early+1)[-1]) if supp else None
    ans = (D,len(I),tuple(sorted(cuts.items())),early,half[early:early+3] if supp else [],
           signed,len(supp),len(bad),bad[:1],all(a<=b for a,b in zip(half,half[1:])))
    for fun in (pref,heights,preds,psi,K,M):
        fun.cache_clear()
    return ans

def splice(top,topw,bot,botw):
    t = max(bot[0],botw[0])
    mu = [top[0]+t,top[1]+t,t+1,bot[0]-1,*bot[1:]]
    lam = tuple(a+t for a in topw)+botw
    return tuple(mu),lam

cases = []
for s in range(6,13):
    cases.append((f"eight r=3 s={s}",*splice((10,8),(9,6,3),(s,4,2,1),(s-2,4,3,1,1)),2))
for r,m in sorted(product(range(3,6),repeat=2),key=lambda p:(sum(p),p)):
    A,a = (3*r+1,3*r-1),(3*r,2*r,r)
    B,b = (2*m,m),(m,m,m)
    for k in ((3,2,4) if (r,m)==(3,3) else (3,)):
        for tag,args in (("AB",(A,a,B,b)),("BA",(B,b,A,a))):
            cases.append((f"{tag} r={r} m={m}",*splice(*args),k))

start = monotonic()
print("label k: D | interval | three-row totals:counts | first degree | first 3 coefficients | signed leading totals | #nonzero | #negative | first negative | monotone half",flush=True)
for label,mu,lam,k in cases:
    res = test(mu,lam,k)
    print(label,k,":",*res,flush=True)
    if res[7] or monotonic()-start>270:
        break
print("seconds",round(monotonic()-start,2),flush=True)
```
