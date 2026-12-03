```python
from functools import cache
from math import comb, factorial, prod
from collections import Counter
from time import monotonic

start = monotonic()
D = (2, 6, 7, 11, 12, 16, 17)
def bit(d): return 1 << (5*d)
def pack(ds): return sum(bit(d) for d in ds)

@cache
def df(d):
    return prod(range(1,2*d+2,2))

@cache
def groups(s):
    if not s: return ()
    d = ((s & -s).bit_length()-1)//5
    m = (s >> (5*d)) & 31
    return ((d,m),) + groups(s-m*bit(d))

@cache
def meta(s):
    ds = groups(s)
    return (sum(m for d,m in ds), sum((d-1)*m for d,m in ds),
            prod(df(d)**m for d,m in ds), prod(factorial(d)**m for d,m in ds))

@cache
def axis(d,m):
    return tuple((i*bit(d),comb(m,i)) for i in range(m+1))

def subs(s):
    z = [(0,1)]
    for d,m in groups(s):
        z = [(a+b,i*j) for b,j in axis(d,m) for a,i in z]
    return z

@cache
def kernel(x,y):
    return tuple((i+j,i,j,comb(i+j,i)*comb(x+y+2-3*(i+j),x+1-3*i))
                 for i in range((x+1)//3+1) for j in range((y+1)//3+1) if i+j)

@cache
def H(s):
    n,w,dbl,fac = meta(s)
    top = (w+2)//3
    if n<=1: return (dbl,)*(top+1)
    t = [factorial(w+n)//fac*dbl]+[0]*top
    for a,m in subs(s):
        b = s-a
        if not a or a>b: continue
        ha,hb = H(a),H(b)
        m *= 1+(a!=b)
        for g,i,j,k in kernel(meta(a)[1],meta(b)[1]):
            t[g] += m*k*ha[i]*hb[j]
    for g in range(1,top+1):
        t[g],r = divmod(t[g]+4*g*t[g-1],2*(2*g+n-1))
        assert not r
    return tuple(t)

@cache
def uu(s):
    w = meta(s)[1]
    assert w%3==1
    g = (w+2)//3
    t = 0
    for a,m in subs(s):
        x = meta(a)[1]
        if x%3!=2: continue
        i = (x+1)//3
        t += m*comb(g,i)*H(a)[i]*H(s-a)[g-i]
    return t

@cache
def N(s):
    # Evaluate F_11 with labels, multiplied by 3*24^g*g!*prod(2d+1)!!.
    n,w,_,_ = meta(s)
    g,r = divmod(w+3,3)
    assert not r and g>=2
    t = 12*g*(g-1)*H(s)[g-2]
    for a,m in subs(s):
        b = s-a
        x = meta(a)[1]
        if x%3==2:
            i = (x+1)//3
            f = m*H(a)[i]
            t += f*(comb(g,i)*uu(b)+12*g*comb(g-1,i)*H(b)[g-1-i])
        elif x%3==0:
            i = x//3
            t += 3*g*m*comb(g-1,i)*H(a)[i]*H(b)[g-1-i]
    k,r = divmod(t,3*(2*g+n-2)*(2*g+n-1))
    assert not r and k>0
    return k

def strip(x):
    assert x>0
    i=0
    while x%5==0:
        i+=1
        x//=5
    return i,x

def C(s,g):
    return 24**g*factorial(g)*meta(s)[2]

@cache
def cert(s):
    v,n = strip(N(s))
    c,u = strip(C(s,(meta(s)[1]+3)//3))
    return c,v,n%125,n*pow(u,-1,125)%125

def family(n):
    def go(j,left,w,s):
        d = D[j]
        if not (left*(d-1)<=w<=16*left): return
        if j==len(D)-1:
            yield s+left*bit(d)
        else:
            for m in range(left+1):
                yield from go(j+1,left-m,w-m*(d-1),s+m*bit(d))
    return list(go(0,n,68,0))

@cache
def sideval(a,h):
    v = strip(H(a)[h])[0]+h//2-strip(C(a,h))[0]
    assert v>=0
    return v

def valuation(s):
    c,v,_,_ = cert(s)
    return v-c

seed = pack((2,)*3+(6,)*3+(7,)*4+(11,17))
assert cert(seed+bit(2))==(26,17,48,57)
assert cert(seed-bit(11)+bit(12))==(27,18,11,47)

for n in (12,17):
    Rs = family(n)
    pivots = {s+bit(2) for s in Rs}
    joins = {s-bit(d)+bit(d+1) for s in Rs for d,m in groups(s)}
    for name,objs in (("pivots",pivots),("distinct joins",joins)):
        hist = Counter()
        best = None
        for s in sorted(objs):
            v = valuation(s)
            hist[v]+=1
            if best is None or v<best[0]:
                best = v,groups(s),cert(s)
            if monotonic()-start>255:
                print("partial",n,name,len(objs),sorted(hist.items()),best,flush=True)
                raise SystemExit
        print(n,name,len(objs),"valuation histogram",sorted(hist.items()),
              "strongest (vI, marks, (vC,vN,Nunit,Iunit mod125))",best,flush=True)

    sums,raw,weighted = Counter(),Counter(),Counter()
    for s in Rs:
        sep2 = even2 = 0
        for a,m in subs(s):
            w = meta(a)[1]
            if w%3!=1: continue
            h = (w+2)//3
            b = s-a
            t = m*comb(24,h)*H(a)[h]*H(b)[24-h]
            sep2 += t
            if not h%2:
                even2 += t
                if sideval(a,h)==sideval(b,24-h)==0:
                    raw[h] += 1
                    if m%5: weighted[h] += 1
        # Independently check all complete numbers together by exact normalized DVV.
        join = sum(m*(2*d+1)*N(s-bit(d)+bit(d+1)) for d,m in groups(s))
        assert 2*N(s+bit(2)) == 2*join+24*24*H(s)[23]+sep2
        e = 12+strip(even2)[0]-strip(C(s,24))[0] if even2 else "infinity"
        sums[e]+=1
        if s==seed: print("seed: valuation of 5^12 times even separating sum",e,flush=True)
    print(n,"valuation of scaled even sum",dict(sums),
          "oriented multiset pairs with unit product before/after multiplicity",
          dict(sorted(raw.items())),dict(sorted(weighted.items())),
          "full DVV identities checked",len(Rs),"seconds",round(monotonic()-start,1),flush=True)
```
