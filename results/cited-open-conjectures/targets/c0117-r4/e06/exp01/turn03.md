```python
from math import comb, factorial
from collections import defaultdict, deque
from sympy import ZZ
from sympy.polys.rings import ring

try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

# Generate Gessel's determinants as I0(2x)^k * Q_k(1/x,I1(2x)/I0(2x)).
# The radial Toda adjacent-minor identity avoids symbolic matrix elimination.
Kmax = 20
R, z, y = ring("z,y", ZZ)
Qold, Qnow = R.one, R.one
def deriv(q,k):
    return -z*z*q.diff(z) + (2-z*y-2*y*y)*q.diff(y) + 2*k*y*q

def row(q,k,N):
    terms = defaultdict(list)
    for (a,j),c in q.items():
        terms[a].append((j,Z(int(c))))
    depth = max(terms)
    cc = [terms[a] for a in range(depth+1)]
    # b_j = d! [x^d] I0^(k-j) I1^j. Keep only the needed coefficient window.
    b = [Z(1)]+[Z(0)]*(k+1)
    window = deque(maxlen=depth+1)
    den = Z(factorial(depth))
    out = []
    for d in range(2*N+depth+1):
        if d:
            p,b = b,[Z(0)]*(k+2)
            for j in range(d%2,k+1,2):
                b[j] = 2*d*((k-j)*p[j+1]+j*p[j-1])//(d+j)
        window.append(b)
        if d>=depth and (d-depth)%2==0:
            s = (d-depth)//2
            v = Z(0)
            for a,(bb,coeffs) in enumerate(zip(window,cc)):
                v = (2*s+a)*v + sum(c*bb[j] for j,c in coeffs)
            u,r = divmod(v,den)
            assert not r and u>0
            out.append(u)
            den = den*(d+1)*(d+2)//((s+1)**2)
    return out

# Three neighboring cumulative widths suffice at the raw certificate index.
# All widths are also needed at the shorter remainder cutoff.
def length(k):
    return max(2700, min(Kmax,k+2)**3//2+80)

F = [[1]+[0]*length(1),[1]*(length(1)+1)]
h = [None,[0]+[1]*length(1)]
raw, ext = [0,1],[0,1]

dims = {():1}
check = [None]
for s in range(1,19):
    nxt = defaultdict(int)
    for shape,v in dims.items():
        for i in range(len(shape)+1):
            p = shape+(0,)
            if not i or p[i-1]>p[i]:
                nxt[p[:i]+(p[i]+1,)+shape[i+1:]] += v
    dims = nxt
    counts = defaultdict(int)
    for shape,v in dims.items():
        counts[shape[0]] += v*v
    check.append(counts)

def minor(a,s):
    return a[s]*a[s+2]-a[s+1]**2

for k in range(2,Kmax+1):
    p = deriv(Qnow,k-1)
    Qold,Qnow = Qnow,(Qnow*(deriv(p,k-1)+z*p)-p*p).exquo(4*Qold)
    N = length(k)
    F.append(row(Qnow,k,N))
    if k==2:
        assert all(u==comb(2*s,s)//(s+1) for s,u in enumerate(F[2]))
    if len(F[k-1]) < len(F[k]):
        # Lower widths were deliberately computed only to their own needed length.
        hn = len(F[k-1])
    else:
        hn = len(F[k])
    h.append([F[k][s]-F[k-1][s] for s in range(hn)])
    assert all(h[k][s]==check[s][k] for s in range(1,19))
    L = k*k*(k-1)**2
    def A(s):
        return minor(F[k],s)+minor(F[k-1],s)
    def certified(s):
        return (minor(h[k],s)>=0 and h[k][s+1]>=(k-1)**2*h[k][s]
                and A(s+1)>=L*A(s))
    lo,hi = k,min(hn-4,k**3//2+70)
    assert certified(hi), (k,hi)
    while lo<hi:
        mid=(lo+hi)//2
        if certified(mid): hi=mid
        else: lo=mid+1
    raw.append(lo)
    e=max(raw[-2:])
    while e>k:
        s=e-1
        if minor(h[k],s)<0:
            break
        if h[k][s+1]*h[k-1][s] < h[k-1][s+1]*h[k][s]:
            break
        e=s
    ext.append(e)
    print("width, raw and extended certificate:",k,lo,e,flush=True)
    if k<14:
        continue

    t,S,B0=k+1,max(ext),(k-1)**2
    last=min(len(v) for v in F[1:])-2
    cuts=[]
    pos=zero=0
    least=None
    for m in range(2,S+1):
        def tail(u):
            fk=F[k]
            if fk[u+1]<B0*fk[u]:
                return False
            bound=F[k-1][u+1]+F[k-1][u]
            bound+=sum(h[i][m-1]*F[t-i][u+1]+h[i][m]*F[t-i][u]
                       for i in range(2,min(k,m)+1))
            return fk[u+1]-fk[u]>=bound
        lo,hi=m,m
        while hi<last and not tail(hi):
            hi=min(2*hi,last)
        if not tail(hi):
            print("Tail bound exhausted at (t,m,n):",t,m,hi,flush=True)
            raise SystemExit
        while lo<hi:
            mid=(lo+hi)//2
            if tail(mid): hi=mid
            else: lo=mid+1
        cuts.append(lo)
        splits=[(h[i][m-1],h[i][m],h[t-i]) for i in range(1,min(k,m)+1)]
        for n in range(m,lo):
            a=sum(v*p[n+1] for v,w,p in splits)
            b=sum(w*p[n] for v,w,p in splits)
            d=a-b
            if d<0:
                print("COUNTEREXAMPLE m,n,t,A,B,D:",m,n,t,a,b,d,flush=True)
                raise SystemExit
            pos+=d>0
            zero+=d==0
            if d>0 and (least is None or d<least[0]):
                least=(d,m,n,a,b)
    print("degree, S, max cutoff, finite (+,0), least (D,m,n,A,B):",
          t,S,max(cuts),(pos,zero),least,flush=True)
```
