```python
from itertools import combinations
from math import comb
from time import monotonic
import numpy as np

# Close the finite gaps for M=330,...,384 below the certified tails from run 2.
# For larger t, prefilter pairs by BOTH leading Fourier coefficients.
P = (1 << 61) - 1
Q = 1 << 30
S = 1 << 144
stamp = np.zeros(1 << 18, dtype=np.int32)
mask = len(stamp)-1
gen = 0

def atan_inv(q):
    den, k, v = q, 0, 0
    while True:
        a = S // ((2*k+1)*den)
        if not a:
            return v, k+1
        v += a if not k & 1 else -a
        den *= q*q
        k += 1

a,ea = atan_inv(5)
b,eb = atan_inv(239)
piS = 16*a-4*b
pierr = 16*ea+4*eb

def cosrow(m):
    row = []
    for r in range(m//2+1):
        x = (2*r*piS)//m
        assert 4*x <= 13*S
        term = val = S
        k = 0
        while term:
            k += 1
            term = (term*x*x)//(S*S*(2*k-1)*(2*k))
            val += -term if k&1 else term
        assert 2*(3*(k+1)+pierr+1)*Q < S
        row.append((2*val*Q)//S)
    return np.array(row+row[-2:0:-1],dtype=np.int64)

def row(d,m):
    b = [0]*m
    w = 1
    for i in range(d+1):
        b[i%m] += w
        w = w*(d-i)//(i+1)
    return b

def advance(b,step):
    def cv(a):
        c = np.convolve(a,step)
        v = c[:len(a)].copy()
        v[:30] += c[len(a):]
        return v
    lo = cv(b & ((1<<31)-1))
    hi = cv(b >> 31)
    x = lo+((hi & ((1<<30)-1))<<31)+(hi>>30)
    return np.where(x>=P,x-P,x)

def sum3(v,ix):
    i,j,k = ix
    return v[i]+v[j]+v[k]

def keys(v,ix):
    z = sum3(v,ix)
    z = (z & P)+(z>>61)
    return np.where(z>=P,z-P,z)

def hits(e,o):
    global gen
    a,b = e,o
    for shift in (0,20,40):
        gen += 1
        stamp[(a>>shift)&mask] = gen
        b = b[stamp[(b>>shift)&mask]==gen]
        if not len(b):
            return ()
        a,b = b,a
    return np.intersect1d(a,b)

def widths(s):
    # q=2^(-7*(n-2)/M^2) <= 2^(-s/2). Each rounded cosine errs
    # by <2/Q, so allow 12 units for a difference of two triple sums.
    return (12+((24*Q+(1<<(4*s))-1)>>(4*s)),
            12+((36*Q+(1<<(5*s//2))-1)>>(5*s//2)))

def nearpairs(E1,E2,O1,O2):
    # x_j=4 cos^2(pi*j/M). As a function of j^2, -x_j has decreasing
    # slope since sinc is decreasing on (0,pi). Thus subtracting x2 times
    # the second moment equation from the first gives
    # |C1| <= 12 sum_{k>=3} ((k^2-4)/3) q^(k^2-1) <= 24 q^8.
    # Subtracting x1 times the equation instead gives
    # |C2| <= 12 sum_{k>=3} ((k^2-1)/3) q^(k^2-4) <= 36 q^5.
    # In each sum successive term ratios are <=3*q^7 for q<=1/4.
    w1,w2 = widths(4)
    ex,ey,ox,oy = E1//w1,E2//w2,O1//w1,O2//w2
    mult = 2*max(abs(ey).max(),abs(oy).max())+5
    k = ex*mult+ey
    perm = np.argsort(k)
    k = k[perm]
    aa,bb = [],[]
    for dx in (-1,0,1):
        for dy in (-1,0,1):
            z = (ox+dx)*mult+oy+dy
            l,r = k.searchsorted(z),k.searchsorted(z,'right')
            cnt = r-l
            ii = np.flatnonzero(cnt)
            if not len(ii):
                continue
            c = cnt[ii]
            pref = np.cumsum(c)-c
            oi = np.repeat(ii,c)
            ei = perm[np.repeat(l[ii]-pref,c)+np.arange(c.sum())]
            keep = (abs(E1[ei]-O1[oi])<=w1)&(abs(E2[ei]-O2[oi])<=w2)
            aa.append(ei[keep])
            bb.append(oi[keep])
    return np.concatenate(aa),np.concatenate(bb)

def verify(t,m,E,O):
    n,h = 30*t+4,15*t+2
    B = {(h+i)%m for r in E+O for i in (r,-r)}
    def D(d,shifts):
        b = row(d,m)
        return tuple(sum((-1 if (d-a+s)&1 else 1)*b[(a-s)%m] for a in B)
                     for s in shifts)
    dif = D(n-3,range(4))
    if dif!=(0,0,0,0):
        return False
    deg = n-4
    while D(deg,(0,))==(0,):
        deg -= 1
    print("EXACT",dict(t=t,n=n,M=m,E=E,O=O,differences=dif,degree=deg,
                       deficit=n-deg),flush=True)
    return True

def search():
    begin = monotonic()
    checks = choices = modular = 0
    step = np.array([comb(30,i) for i in range(31)],dtype=np.int64)
    first = 322
    initial = row(30*first+1,30*first+2)
    for m in range(330,385,2):
        cap = (4084 if m<=336 else 4326 if m<=352 else 4837 if m<=368 else 5267)
        b = np.array([sum(initial[i::m])%P for i in range(m)],dtype=np.int64)
        rr = np.arange(m//2)
        ei,oi = [np.array(list(combinations(range(p,m//2,2),3)),dtype=np.intp).T.copy()
                 for p in (2,1)]
        c = cosrow(m)
        E1,O1 = sum3(c,ei),sum3(c,oi)
        E2,O2 = sum3(c,2*ei % m),sum3(c,2*oi % m)
        prev = 3
        counts = []
        for t in range(first,cap):
            n,h = 30*t+4,15*t+2
            s = (14*(n-2))//(m*m)
            if s>=4 and s!=prev:
                if prev<4:
                    ae,ao = nearpairs(E1,E2,O1,O2)
                w1,w2 = widths(s)
                keep = (abs(E1[ae]-O1[ao])<=w1)&(abs(E2[ae]-O2[ao])<=w2)
                ae,ao = ae[keep],ao[keep]
                ue,ie = np.unique(ae,return_inverse=True)
                uo,io = np.unique(ao,return_inverse=True)
                ee,oo = ei[:,ue].copy(),oi[:,uo].copy()
                counts.append((t,len(ae)))
                prev = s
                if not len(ae):
                    checks += cap-t
                    choices += (cap-t)*ei.shape[1]*oi.shape[1]
                    break
            v0 = (b[(h+rr)%m]+b[(h-rr)%m])%P
            v1 = (b[(h+rr-1)%m]+b[(h-rr-1)%m])%P
            v = (v0+(((v1 & ((1<<58)-1))<<3)|(v1>>58)))%P
            if s<4:
                e,o = keys(v,ei),keys(v,oi)
                pairs = ((i,j) for z in hits(e,o) for i in np.flatnonzero(e==z)
                         for j in np.flatnonzero(o==z))
            else:
                hit = np.flatnonzero(keys(v,ee)[ie]==keys(v,oo)[io])
                pairs = zip(ae[hit],ao[hit])
            for i,j in pairs:
                modular += 1
                if verify(t,m,tuple(map(int,ei[:,i])),tuple(map(int,oi[:,j]))):
                    return
            checks += 1
            choices += ei.shape[1]*oi.shape[1]
            b = advance(b,step)
        print("all t>=273 through even M",m,"new finite pairs",checks,
              "new six-radius choices",choices,"modular hits",modular,
              "Fourier survivors (first, last)",counts[:1],counts[-1:],
              "seconds",round(monotonic()-begin,1),flush=True)
        if monotonic()-begin>240:
            break

search()
```
