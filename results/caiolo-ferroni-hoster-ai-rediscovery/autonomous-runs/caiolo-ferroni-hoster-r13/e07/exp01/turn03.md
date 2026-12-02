```python
from itertools import product
from math import comb, prod, gcd, isqrt
from collections import Counter
from functools import reduce
from fractions import Fraction
from time import monotonic
import numpy as np

start = monotonic()
def canon(v):
    return min(v, v[::-1])

V = sorted({canon(v) for v in product(range(5), repeat=4)}, key=lambda v:(sum(v),v))
idx = {v:i for i,v in enumerate(V)}
size = list(map(sum,V))
N = max(size)
M = tuple(range(1,N+1))
rmax = N
W = 192
X = 1 << W
assert X > 2**(N-1) * (N+max(M)*comb(N,2))**N

anc, spl, mode, tails = [], [], [], []
for v in V:
    j = next((j for j in range(4) if v[j]),0)
    a, s = Counter(), Counter()
    for u in product(*(range(t+1) for t in v)):
        if not any(u) or u == v:
            continue
        w = tuple(t-b for t,b in zip(v,u))
        key = idx[canon(u)],idx[canon(w)]
        c = prod(comb(t,b) for t,b in zip(v,u))
        s[key] += c
        if u[j]:
            a[key] += c*u[j]//v[j]
    anc.append([(u,w,c) for (u,w),c in a.items()])
    spl.append([(u,w,c) for (u,w),c in s.items()])
    edge = any(v[j]*v[j+1] for j in range(3))
    iso = [j for j in range(4) if v[j] and not (j and v[j-1]) and not (j<3 and v[j+1])]
    mode.append(0 if not edge else 2 if iso else 1)
    ts = []
    if mode[-1] == 2:
        j, = iso
        for h in range(1,v[j]+1):
            t = tuple(h if i==j else 0 for i in range(4))
            w = tuple(z-b for z,b in zip(v,t))
            ts.append((idx[canon(t)],idx[canon(w)],comb(v[j],h)))
    tails.append(ts)
K = N+1
C = [[comb(k,p) for k in range(p,K)] for p in range(K)]

def palette(old, q, inv, mask):
    Y = [[0]*K]
    new = [[0]*K]
    src = new if inv else old
    diff = {}
    for i in range(1,len(V)):
        s = [0]*K
        for u,w,c in anc[i]:
            s = [a+c*b*d for a,b,d in zip(s,src[u],Y[w])]
        s = [(q*a)&mask for a in s]
        if mode[i] == 0:
            proper = [k*s[1] for k in range(K)]
        elif mode[i] == 1:
            proper = s
        else:
            proper = s[:]
            for t,w,mult in tails[i]:
                for p,delta in enumerate(diff[t],1):
                    z = mult*delta*(-1)**p
                    if z:
                        for k,ck in enumerate(C[p],p):
                            proper[k] += ck*z*Y[w][k-p]
        sg = -1 if inv else 1
        new.append([(a+sg*b)&mask for a,b in zip(old[i],proper)])
        Y.append([(a+b)&mask for a,b in zip(src[i],s)])
        if sum(bool(t) for t in V[i])==1:
            d = [q*t for t in Y[i][:size[i]+1]]
            ds = []
            while len(d)>1:
                d = [(b-a)&mask for a,b in zip(d,d[1:])]
                ds.append(d[0])
            diff[i] = ds
    return new

def zero(old,b,q,inv,mask):
    e,new = [[1]],[[1]]
    src = new if inv else old
    for i in range(1,len(V)):
        n = size[i]
        a = [0]*(n+1)
        a[1] = b[i]
        for u,w,c in anc[i]:
            z = c*b[u]
            if z:
                for k,entry in enumerate(e[w][1:],2):
                    a[k] += z*entry
        a = [x&mask for x in a]
        e.append(a)
        f = a[:]
        for u,w,c in spl[i]:
            z = c*src[u][-1]
            if z:
                for k,entry in enumerate(e[w][1:],1):
                    f[k] += z*entry
        t,row = 0,[0]
        sg = -1 if inv else 1
        for r in range(1,n+1):
            t = (q*(t+f[n-r+1]))&mask
            row.append((old[i][r]+sg*t)&mask)
        new.append(row)
    return new

D = (rmax-1)//2
B = [list(range(K)) if n==1 else [0]*K for n in size]
U = {m:[[1] if n==0 else [0]*(n+1) for n in size] for m in M}
H = {m:[[0]*(n+1) for n in size] for m in M}
for j in range(D+1):
    mod = 1 << (W*(D+1-j))
    mask = mod-1
    bm = mod*16-1
    for q,inv in ((-1,True),(-X,False)):
        oldB = B
        B = palette(B,q,inv,bm)
        bs = B if inv else oldB
        for m in M:
            tw = m&-m
            oddinv = pow(m//tw,-1,mod)
            assert all(row[m]%tw == 0 for row in bs)
            b = [((row[m]//tw)*oddinv)&mask for row in bs]
            U[m] = zero(U[m],b,q,inv,mask)
    for m in M:
        for i,v in enumerate(V):
            if min(v):
                for r in range(7,size[i]+1):
                    H[m][i][r] += ((1-X)*U[m][i][r]) << (W*j)
    print("kernel power",j+1,"/",D+1,"seconds",round(monotonic()-start,1),flush=True)

def gamma(i,m,r):
    h = H[m][i][r]
    g = []
    for k in range((r-1)//2+1):
        hk = (h>>(W*k))&(X-1)
        g.append(hk-sum(t*comb(r-1-2*j,k-j) for j,t in enumerate(g)))
    return tuple(g)

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    d = abs(reduce(gcd,a))
    return [t//d for t in a]

def sturm(f):
    a = primitive(list(f))
    seq = [a,primitive([i*a[i] for i in range(1,len(a))])]
    while seq[-1]:
        a,b = seq[-2][:],seq[-1]
        while len(a)>=len(b):
            shift = len(a)-len(b)
            c = a[-1]*(1 if b[-1]>0 else -1)
            a = [abs(b[-1])*t for t in a]
            for j,t in enumerate(b):
                a[shift+j] -= c*t
            a = primitive(a)
        seq.append([-t for t in a])
    seq.pop()
    if len(seq[-1])!=1:
        import sympy as sp
        z = sp.Symbol("z")
        p = sp.Poly.from_list(list(f)[::-1],z).sqf_part()
        return sturm([int(t) for t in reversed(p.all_coeffs())])
    def var(a):
        s = [t>0 for t in a if t]
        return sum(x!=y for x,y in zip(s,s[1:]))
    return len(seq[0])-1,var([a[-1]*(-1)**(len(a)-1) for a in seq]),var([a[0] for a in seq])

def newton(a):
    out = []
    while a:
        out.append(a[0])
        a = [tuple(y-x for x,y in zip(p,q)) for p,q in zip(a,a[1:])]
    while out and not any(out[-1]):
        out.pop()
    return out

def value(w,m):
    cs = [comb(m-1,j) for j in range(len(w))]
    return tuple(sum(a*b for a,b in zip(col,cs)) for col in zip(*w))

def eval_rat(g,t):
    n,d = t.numerator,t.denominator
    return sum(a*n**j*d**(len(g)-1-j) for j,a in enumerate(g))

def pos_after(a,s):
    # All forward differences of this separator evaluation at m=1+s.
    return all(sum(comb(s,k)*a[j+k] for k in range(min(s,len(a)-1-j)+1))>0
               for j in range(len(a)))

hist,shift_hist,grid,finite = Counter(),Counter(),Counter(),Counter()
unresolved,fail = [],[]
checks = {
    ((1,2,3,1),2,7):(53550,1488660,3955511,764049),
    ((2,3,4,1),8,9):(1167042356208,122378512086263,1181341842135439,1764831605259802,229527507451284),
    ((4,4,4,4),32,14):(109060493669231575206714144768,240088145897214487719791282533980,24076784825405953380815454296687532,443780877347158705349563185273671756,2127294439778178111950188953906799766,2698988718264788715603680527484746816,648795282430234566452355628040991456)
}
for (v,m,r),g in checks.items():
    i = idx[canon(v)]
    w = newton([gamma(i,t,r) for t in M])
    assert value(w,m)==g,(v,m,r)

samples = []
for i,v in enumerate(V):
    if not min(v):
        continue
    for r in range(7,size[i]+1):
        d = (r-1)//2
        w = newton([gamma(i,m,r) for m in M])
        assert len(w)<=r
        hist[r,len(w)-1] += 1
        for m in (2,3,4,8,32):
            g = value(w,m)
            s = sturm(g)
            grid[r,s] += 1
            if g[0]<=0 or s[1]-s[2]!=s[0]:
                fail.append((v,r,m,g,s))
        lead = w[-1]
        s = sturm(lead)
        if s!=(d,d,0) or min(lead[0],lead[-1])<=0:
            unresolved.append((v,r,"leading polynomial",lead,s))
            continue
        rr = sorted(abs(t.real) for t in np.roots(np.array(lead[::-1],dtype=float)))
        ts = [-Fraction(float(np.sqrt(a*b))).limit_denominator(1024) for a,b in zip(rr,rr[1:])]
        rows = [[p[0] for p in w]]
        rows += [[(-1)**j*eval_rat(p,t) for p in w] for j,t in enumerate(ts,1)]
        rows += [[p[-1] for p in w]]
        assert all(a[-1]>0 for a in rows) and all(t<0 for t in ts) and all(a>b for a,b in zip(ts,ts[1:]))
        S = 0
        while S<=1024 and not all(pos_after(a,S) for a in rows):
            S = 2*S if S else 1
        if S>1024:
            unresolved.append((v,r,"shift > 1024"))
            continue
        lo,hi = -1,S
        while hi-lo>1:
            mid = (hi+lo)//2
            if all(pos_after(a,mid) for a in rows):
                hi = mid
            else:
                lo = mid
        S = hi
        shift_hist[S+1] += 1
        for m in range(1,S+1):
            g = value(w,m)
            s = sturm(g)
            finite[r,s] += 1
            if s!=(d,d,0) or g[0]<=0:
                fail.append((v,r,m,g,s))
        if v==(4,4,4,4) and r in (14,16) or v==canon((1,2,3,1)) and r==7:
            samples.append((v,r,len(w)-1,lead,list(map(str,ts)),S+1,value(w,32)))
print("canonical pairs by (rank,m-degree)",sorted(hist.items()))
print("finite grid by (rank,Sturm triple)",sorted(grid.items()))
print("all-m certificates: first certified m -> count",sorted(shift_hist.items()))
print("exceptional small m checked individually",sorted(finite.items()))
print("unresolved",len(unresolved),unresolved[:4],"failures",len(fail),fail[:3])
print("samples (v,r,m-degree,leading Newton row,separators,first m,G at 32)",samples)
```
