```python
from math import comb
from functools import cache
from fractions import Fraction
from time import monotonic

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def add(D,p,w,length):
    if not w:
        return
    for j,c in enumerate(p):
        z = w*c
        D[j] += z
        D[j+length] -= z

def finish(D):
    out = []
    v = 0
    for z in D[:-1]:
        v += z
        out.append(v)
    assert v+D[-1] == 0
    return tuple(out)

def sign(i):
    return -1 if i%2 else 1

@cache
def boolean(k):
    if not k:
        return (1,)
    D = [0]*(k+2)
    for i in range(k):
        add(D,boolean(i),sign(k-i+1)*C(k,i),k-i+1)
    return finish(D)

@cache
def circuit_free(b,k):
    # Bottom entry of D^{-1} on U_{b-1,b} plus k coloops.
    if b <= 2:
        return boolean(b-1+k)
    r = b-1+k
    D = [0]*(r+2)
    for i in range(r):
        count = C(b+k,i)-C(k,i-b)-b*C(k,i-b+1)
        add(D,boolean(i),sign(r-i+1)*count,r-i+1)
    for j in range(k):
        add(D,circuit_free(b,j),sign(k-j+1)*C(k,j),k-j+1)
    return finish(D)

def gamma(p):
    assert p == p[::-1]
    m = len(p)-1
    g = []
    for k in range(m//2+1):
        g.append(p[k]-sum(v*C(m-2*j,k-j) for j,v in enumerate(g)))
    return tuple(g)

def data(n):
    r = n-3
    D = [0]*(r+1)
    for t in range(4,n+1):
        add(D,boolean(n-t),sign(t-2)*C(n,t),t-3)
    p = gamma(finish(D))
    ds = {2:(0,)*len(p)}
    for s in range(3,n):
        b = n-s
        D = [0]*(r+1)
        # Complement of size t>=4 ceases to be cyclic of rank three
        # iff at least t-1 of its elements belong to this line.
        for t in range(4,s+2):
            add(D,boolean(n-t),sign(t-3)*(C(s,t)+b*C(s,t-1)),t-3)
        # A complement of t>=3 elements inside this line is cyclic of
        # rank two. Its dual flat restricts to U_{b-1,b} plus s-t coloops.
        for t in range(3,s+1):
            add(D,circuit_free(b,s-t),sign(t-1)*C(s,t),t-2)
        ds[s] = gamma(finish(D))
        assert p[0]+ds[s][0] == (C(n-2,2) if b == 1 else C(n-1,3)-C(s,3))
    return p,ds

def horner(p,a,e):
    # 2^(e*d) p(-a/2^e)
    v = p[-1]
    k = e
    for i in range(len(p)-2,-1,-1):
        v = (p[i]<<k)-a*v
        k += e
    return v

def worst(n,P,A):
    # P = signed uniform evaluation, A[s] = signed line correction.
    # Minimize over s by a prefix minimum of A[s]/binom(s,2).
    N = C(n,2)
    pref = {}
    u,v = 0,1
    for s in range(2,n):
        b = C(s,2)
        if A[s]*v < u*b:
            u,v = A[s],b
        pref[s] = u,v
    best = None
    for m in range(2,n):
        u,v = pref[min(m,n-m+1)]
        h = (P+A[m])*v + (N-C(m,2))*u
        if best is None or h*best[1] < best[0]*v:
            best = h,v
    return best

def certificate(n,p,ds,steps):
    d = len(p)-1
    assert worst(n,p[0],{s:g[0] for s,g in ds.items()})[0] > 0
    assert worst(n,p[-1],{s:g[-1] for s,g in ds.items()})[0] > 0
    # Group dyadics by sign of the uniform polynomial. Try the middle
    # of each gap first, checking all conditioned corners exactly.
    gaps = []
    for j in range(-n-6,n.bit_length()*2+4):
        for k in range(steps,2*steps):
            t = Fraction(-k,steps)*(Fraction(2)**j)
            a,e = -t.numerator,t.denominator.bit_length()-1
            v = horner(p,a,e)
            if not v:
                continue
            sg = 1 if v>0 else -1
            if not gaps or gaps[-1][0] != sg:
                gaps.append((sg,[]))
            gaps[-1][1].append((a,e,v))
    if len(gaps) != d+1:
        return
    pts = [Fraction(0)]
    for sg,values in gaps[1:-1]:
        inds = sorted(range(len(values)),key=lambda i:abs(2*i+1-len(values)))
        for i in inds:
            a,e,v = values[i]
            w = worst(n,sg*v,{s:sg*horner(g,a,e) for s,g in ds.items()})
            if w[0] > 0:
                pts.append(Fraction(-a,1<<e))
                break
        else:
            return
    assert len(pts) == d
    return pts

start = monotonic()
last = 11
ncorners = 0
for n in range(12,121):
    p,ds = data(n)
    if n == 12:
        assert p == (165,63722,1239001,3127382,631621)
        assert tuple(u+v for u,v in zip(p,ds[10])) == (45,18418,372794,972093,201939)
    for steps in (8,16,32,64):
        pts = certificate(n,p,ds,steps)
        if pts is not None:
            break
    if pts is None:
        print("unresolved n",n,flush=True)
        break
    last = n
    ncorners += sum(min(m,n-m+1)-1 for m in range(2,n))
    if n in (12,24,40,60,80,100,120):
        print("n",n,"degree",len(pts),"grid",steps,"elapsed",round(monotonic()-start,1),
              "first/last interior",str(pts[1]),str(pts[-1]),flush=True)
        if n == 12:
            print("uniform plus deltas",p,ds,"new separators",list(map(str,pts)))
    if monotonic()-start > 231:
        break
print("certified contiguous range 12 through",last,"conditioned corners total",ncorners,flush=True)
```
