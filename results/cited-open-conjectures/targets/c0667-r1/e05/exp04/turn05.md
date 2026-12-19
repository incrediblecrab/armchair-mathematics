```python
from fractions import Fraction as F
import mpmath as mp

# Check how the seed family behaves when only the bridge length grows.
# Rank *all* sites at each sampled order, even when their gaps coincide
# to ordinary floating-point precision.
mp.mp.prec = 456
bits = 400
Q = 1 << bits

def cometgap(h, d):
    # For q+1/q=x>2 the symmetric/antisymmetric Schur factors have
    # positive denominators and numerators f_+(q), f_-(q).
    def root(sign):
        def f(q):
            return 1-(h-1)*q*q + sign*q**(d+2)*(q*q-(h-1))
        lo = mp.mpf(0)
        hi = (1+1/mp.sqrt(h-1))/2
        assert f(hi) < 0
        for _ in range(bits+4):
            q = (lo+hi)/2
            if f(q) > 0:
                lo = q
            else:
                hi = q
        a = int(lo*Q)-2
        b = int(hi*Q)+3
        def exact(j):
            return ((Q*Q-(h-1)*j*j) << ((d+2)*bits)) + sign*j**(d+2)*(j*j-(h-1)*Q*Q)
        assert 0 < a < b < Q and exact(a)>0>exact(b)
        return F(b,Q)+F(Q,b), F(a,Q)+F(Q,a)
    r,s = root(1),root(-1)
    # The two disjoint sign brackets are above 2; removing the two
    # hubs leaves only paths and isolates, so these are the top ranks.
    assert r[0] > s[1] > 2
    return r[0]-s[1], r[1]-s[0]

def above(s,a):
    aa,bb,ab2 = a*a,Q*Q,(a*Q)**2
    prev,cur,last,changes = 0,1,1,0
    for v in s:
        prev,cur = cur,(aa-v*bb)*cur-ab2*prev
        if cur:
            sg = 1 if cur>0 else -1
            changes += sg != last
            last = sg
    return changes

def sitegap(d,i):
    k,m = 6,2
    spine = [0]*(d+2*m+2)
    spine[m]=spine[m+d]=k
    spine[m+i]=1
    # Fast proposals via the 2-by-2 Schur matrix. The extra leaf
    # changes the interior path resolvent by a rank-one update.
    def schur(x):
        q = 2/(x+mp.sqrt(x*x-4))
        y = q*q
        w = 1-y**d
        t = q*(1-y**(d-1))/w
        l,r = q**i*(1-y**(d-i))/w,q**(d-i)*(1-y**i)/w
        den = x-q*(1-y**i)*(1-y**(d-i))/((1-y)*w)
        b = q**(d-1)*(1-y)/w+l*r/den
        z = x-k/x-t
        L = z-q*(1-y**m)/(1-y**(m+1))-l*l/den
        R = z-q*(1-y**(m+1))/(1-y**(m+2))-r*r/den
        return L*R-b*b,L+R
    cells=[]
    for rank in (1,2):
        lo,hi = mp.mpf('2.4'),mp.mpf(4)
        for _ in range(35):
            x=(lo+hi)/2
            det,tr=schur(x)
            count=1 if det<0 else (2 if tr<0 else 0)
            if count>=rank:
                lo=x
            else:
                hi=x
        x=mp.findroot(lambda x:schur(x)[0],(lo,hi),verify=False)
        a=int(x*Q)-2
        b=a+5
        assert above(spine,a)==rank and above(spine,b)==rank-1
        cells.append((a,b))
    return F(cells[0][0]-cells[1][1],Q), F(cells[0][1]-cells[1][0],Q)

def scientific(L,U):
    # (a,b,e) denotes a*10^e <= value <= b*10^e.
    e=len(str(L.numerator))-len(str(L.denominator))-6
    scale=F(10)**e
    if L/scale < 10**6:
        e-=1
        scale/=10
    return int(L//scale),-int((-U)//scale),e

for n in (37,59,99,149,199):
    d=n-19
    C={h:cometgap(h,n-2*h-1) for h in range(3,(n-2)//2+1)}
    h=min(C,key=lambda j:C[j][1])
    G=C[h]
    # h=0,1 are paths, h=2 is the double fork. All have g>n^-2
    # by the explicit gap formulas in Lemma 5.1.
    assert G[1]<F(1,n*n) and all(G[1]<v[0] for j,v in C.items() if j!=h)
    seq=[2]+[i for i in range(1,(d-1)//2+1) if i!=2]
    rs={i:sitegap(d,i) for i in seq}
    ids=sorted(rs,key=lambda j:rs[j][0])
    assert all(rs[a][1]<rs[b][0] for a,b in zip(ids,ids[1:]))
    g=rs[ids[0]]
    print("n,d, winning comet k, number of strictly ranked sites:",n,d,h,len(ids))
    print("site order is [2,3,...,imax,1]:",ids==list(range(2,(d-1)//2+1))+[1],
          "best and runner-up:",ids[:2])
    print("best gap enclosure (a,b,e):",scientific(*g),
          "best g/G_n enclosure (a,b,e):",scientific(g[0]/G[1],g[1]/G[0]),flush=True)
```
