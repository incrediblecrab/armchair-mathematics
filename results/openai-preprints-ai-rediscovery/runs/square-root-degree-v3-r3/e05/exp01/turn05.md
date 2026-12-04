```python
from functools import lru_cache
from itertools import product, combinations_with_replacement
from math import comb
from fractions import Fraction as F
from collections import defaultdict, Counter

# Cubic-specific compression. In sign coordinates z=1-2p, each coordinate
# derivative is quadratic. Its three values at -1,0,1 are given by two
# corner sensitivity bits and a single unbiased Fourier coefficient.
# Enumerate a necessary-condition relaxation of ALL cubic gates, not just
# gates in the seed collection. Scale every sign Fourier coefficient by 4.
N=12  # degree-3 junta bound: each relevant influence >=1/4, total <=3
def ch(n,k):
    return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def bands(n,levels):
    for k in range(n+1):
        row=sum(v*sum((-1)**j*ch(d,j)*ch(n-d,k-j) for j in range(d+1))
                for d,v in enumerate(levels))
        cap=4*ch(n,k)
        if abs(row)>cap or (cap-row)%8: return False
    return True

def lists(prefix=(), budget=6, lower=1):
    yield prefix
    for a in range(lower,budget+1):
        yield from lists(prefix+(a,),budget-a,a)

grid=sorted({F(a,64) for a in range(1,33)}|{F(1,2**k) for k in range(7,11)})
# Profile is (mean, linear, quadratic, cubic) plus a histogram of local
# quadratic derivative polynomials. Output complement will be added later.
profiles=set()
@lru_cache(None)
def local(c,L,B,H,w,ep,en,P,T):
    b=2*(ep*P+en*T)
    h=2*(ep*P-en*T)-w
    for s in (-1,1):
        row=(c+s*w,L-w+s*b,B-b+s*h,H-h)
        if abs(row[0])+abs(row[1])>6 or not bands(N-1,row):return None
    return w,b,h
for c in range(-4,5):
    ep=1
    for mag in lists(budget=6-abs(c)):
        if sum(x*x for x in mag)+c*c>16 or any(x>4-abs(c) for x in mag):continue
        for ws in {tuple(sorted(x*y for x,y in zip(mag,signs)))
                   for signs in product((-1,1),repeat=len(mag))}:
            L=sum(ws)
            for en in (-1,1):
                B=2*(ep+en)-c
                H=2*(ep-en)-L
                if not bands(N,(c,L,B,H)):continue
                dp=L+2*B+3*H
                dn=L-2*B+3*H
                if dp%4 or dn%4:continue
                E=ep*dp//4
                J=-en*dn//4
                if not 0<=E<=N or not 0<=J<=N:continue
                # For each nonzero w specify the pair of sensitivities at
                # the two antipodal corners. Equal w's are exchangeable.
                opts=[]
                for w,m in sorted(Counter(ws).items()):
                    pairs=[(u,v,local(c,L,B,H,w,ep,en,u,v))
                           for u,v in product(range(2),repeat=2)]
                    opts.append(list(combinations_with_replacement(
                        [r for r in pairs if r[-1] is not None],m)))
                for blocks in product(*opts):
                    assigned=sum(blocks,())
                    e=E-sum(r[0] for r in assigned)
                    j=J-sum(r[1] for r in assigned)
                    n=N-len(ws)
                    if not 0<=e<=n or not 0<=j<=n:continue
                    for both in range(max(0,e+j-n),min(e,j)+1):
                        polys=[r[2] for r in assigned]
                        for u,v,num in [(1,1,both),(1,0,e-both),(0,1,j-both),
                                        (0,0,n-e-j+both)]:
                            if not num:continue
                            row=local(c,L,B,H,0,ep,en,u,v)
                            if row is None:break
                            polys.extend([row]*num)
                        else:
                            # Pair/triple Fourier squared masses are integers
                            # of known parity. For each coordinate use its
                            # incident energy >= absolute derivative mean,
                            # and >= 1/4 whenever it is relevant.
                            X=sum(x*x for x in ws)
                            rem=16-c*c-X
                            bmin=sum(abs(b) for w,b,h in polys)
                            hmin=sum(abs(h) for w,b,h in polys)
                            imin=sum(max(4*abs(w),4*int(bool(w or b or h)),
                                         w*w+abs(b)+abs(h)) for w,b,h in polys)
                            if not any((t-B)%2==0 and (rem-t-H)%2==0
                                       and 2*t>=bmin and 3*(rem-t)>=hmin
                                       and X+2*t+3*(rem-t)>=imin
                                       for t in range(rem+1)):continue
                            profiles.add(((c,L,B,H),tuple(sorted(polys))))
print("surviving cubic local profiles:",len(profiles),flush=True)

def upper(points):
    best={}
    for x,y,t in points:
        if x not in best or y>best[x][0]:best[x]=y,t
    h=[]
    for x,(y,t) in sorted(best.items()):
        while len(h)>1:
            a,b,_=h[-2];c,e,_=h[-1]
            if (e-b)*(x-c)>(y-e)*(c-a):break
            h.pop()
        h.append((x,y,t))
    return h

scores=[]
for p in grid:
    z=1-2*p
    a,b=z.as_integer_ratio()
    u=b**3
    points=[]
    for tag in profiles:
        (c,L,B,H),rows=tag
        # q has unit 8*b^3; M has unit 4*b^2.
        v=c*u+L*a*b*b+B*a*a*b+H*a**3
        m=sum(abs(w*b*b+t*a*b+h*a*a) for w,t,h in rows)
        points.extend([(4*u-v,m,(1,tag)),(4*u+v,m,(-1,tag))])
    hull=upper(points)
    target=8*p*u
    for (x,y,t),(v,w,s) in zip(hull,hull[1:]):
        if x<=target<=v:
            lam=(target-x)/(v-x)
            gain=(y+lam*(w-y))/(4*b*b)
            scores.append((gain,p,(t,s,lam)))
            break
print("best relaxed stationary gain, p, endpoints, right weight:",max(scores))
print("biases escaping sqrt(3):",[(str(p),round(float(g),6)) for g,p,_ in scores if g*g>3])
```
