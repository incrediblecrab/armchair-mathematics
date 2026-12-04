```python
import itertools as I, math, numpy as np, time
from collections import Counter

# Replace the catalog by ANY pure-p partner with at most d active partials
# at p, d its degree. Write v(x)=x(1-x), W(x)=max(3,1/v(x)-3).
# Its absolute derivative sum is <= sqrt(d)*g, where
# g = sqrt(v(q)/v(p))*min(1,(W(p)/W(q))**(1/4)).
# Certify the resulting sufficient inequality for ALL stationary q and all
# nonnegative degree-weight ratios, not just roots from a partner catalog.
D = 2**22
trip = list(I.combinations_with_replacement(range(4),3))
ids = [a for a in I.product(range(20),repeat=3)
       if a==min(a,a[1:]+a[:1],a[2:]+a[:2])]
lab = np.array([[j]+[z for i in a for z in trip[i]] for j in range(4) for a in ids])
ts = (lab[:,1:].reshape(-1,3,3)<2).sum(axis=2)
def rowext(t,ct):
    return (np.maximum(t,ct[:,None]+np.minimum(t,2))+
            np.minimum(np.roll(t,-1,axis=1),2)).max(axis=1)
hirow = rowext(ts,lab[:,0]<2)
lorow = 5-rowext(3-ts,lab[:,0]>=2)
Iall = np.arange(len(lab))
assert len(Iall)==10720

def mul(a,b,c,d):
    e,f,g,h = a*c,a*d,b*c,b*d
    return (np.minimum(np.minimum(e,f),np.minimum(g,h))//D,
            -((-np.maximum(np.maximum(e,f),np.maximum(g,h)))//D))
def posmul(a,b):
    return a*b//D
def upmul(a,b):
    return -((-a*b)//D)
def upperG(pl,qh):
    # Both v and sqrt(v)/W^(1/4) are monotone on [0,1/2].
    pv,qv = pl*(D-pl),qh*(D-qh)
    wp,wq = max(3*pv,D**2-3*pv),max(3*qv,D**2-3*qv)
    n1,d1 = qv**2,pv**2
    n2,d2 = qv**3*wp,pv**3*wq
    n,d = (n1,d1) if n1*d2<=n2*d1 else (n2,d2)
    return math.isqrt(math.isqrt(D**4*n//d))+1

def screen(ix,pl,ph,ql,qh):
    L = lab[ix]
    lo = np.array([pl,D-ph,ql,D-qh])[L]
    hi = np.array([ph,D-pl,qh,D-ql])[L]
    c,C = lo[:,0,None],hi[:,0,None]
    x,X = lo[:,1:].reshape(-1,3,3),hi[:,1:].reshape(-1,3,3)
    y,Y = D-X,D-x
    def tr(a,op):
        return op(op(a[:,:,0],a[:,:,1]),a[:,:,2])
    u,U = tr(x,posmul),tr(X,upmul)
    v,V = tr(y,posmul),tr(Y,upmul)
    w,W = np.maximum(0,D-U-V),np.minimum(D,D-u-v)
    w,W = np.roll(w,-1,axis=1),np.roll(W,-1,axis=1)
    h,H = posmul(D-C,u)-upmul(C,V),upmul(D-c,U)-posmul(c,v)
    e,E = mul(h,H,w,W)
    possible = (c[:,0]+e.sum(axis=1)<=ph)&(C[:,0]+E.sum(axis=1)>=pl)
    if not possible.any(): return ix[:0],len(ix)
    dc = np.maximum(abs(D-upmul(U+V,W).sum(axis=1)),
                    abs(D-posmul(u+v,w).sum(axis=1)))
    a = dc*(L[:,0]<2)
    b = dc*(L[:,0]>=2)
    h,H = np.roll(h,1,axis=1),np.roll(H,1,axis=1)
    for k in range(3):
        j,m = (k+1)%3,(k+2)%3
        du,dU = posmul(x[:,:,j],x[:,:,m]),upmul(X[:,:,j],X[:,:,m])
        # diff = dv - du = 1 - x_j - x_m exactly.
        f,F = D-X[:,:,j]-X[:,:,m],D-x[:,:,j]-x[:,:,m]
        z,Z = mul(c,C,f,F)
        e,E = mul(h,H,f,F)
        low,high = mul(np.maximum(0,du+z),np.minimum(D,dU+Z),w,W)
        ab = np.maximum(abs(e+low),abs(E+high))
        mask = L[:,1+k::3]<2
        a += (mask*ab).sum(axis=1)
        b += ((~mask)*ab).sum(axis=1)
    B = upmul(b,upperG(pl,qh))
    assert int(max(a.max(),B.max())) < 120*D
    ok = (a+B)**2 < 5*D**2
    for low,r in [(True,hirow[ix]),(False,lorow[ix])]:
        s = 5-r
        # The clipped maximum for weights (1,z) is at z=1 or rB/(sa).
        use = ((r*B<s*a) if low else (r*B>s*a)) & (r*s!=0)
        ok &= (~use)|(s*a*a+r*B*B < r*s*D**2)
    return ix[possible&~ok],int((~possible).sum())

stats = Counter()
miss = []
def rec(ix,pl,ph,ql,qh,dep):
    rem,no = screen(ix,pl,ph,ql,qh)
    stats['sign'] += no
    stats['bound'] += len(ix)-len(rem)-no
    if not len(rem): return
    if dep>=9 or time.monotonic()-start>235:
        stats['open'] += len(rem)
        if len(miss)<8:
            miss.append((len(rem),lab[rem[0]].tolist(),(pl,ph,ql,qh),dep))
        return
    pm,qm = (pl+ph)//2,(ql+qh)//2
    for l,h in [(pl,pm),(pm,ph)]:
        for i,j in [(ql,qm),(qm,qh)]:
            rec(rem,l,h,i,j,dep+1)

# By self-duality of the quintic and availability of both signs of each
# type we may complement p and q independently. q ranges all the way to 0.
start = time.monotonic()
for k in range(2,9):
    before = stats.copy()
    for j in range(2,10):
        rec(Iall,D//2**k,D//2**(k-1),0 if j==9 else D//2**j,D//2**(j-1),0)
    print("p shell",k,"leaf counts",dict(stats-before),"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>235: break
print("unresolved examples:",miss)
```
