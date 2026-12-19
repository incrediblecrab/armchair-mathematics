```python
from math import isqrt, floor
from functools import lru_cache
from collections import Counter
import numpy as np

# Aim: locate the minimum of F=R^2-T on the entire unbounded
# two-hub family without a private-leaf clique, including simultaneous
# sharing, hub edge, and private cross-matching. Target for non-C5: 16/25.
# x>=y are hub degrees BEFORE the optional hub edge, s shared, p matched.
D = 1 << 26
D2 = D*D
@lru_cache(None)
def wt(d):
    return isqrt(D2//d)
@lru_cache(None)
def disc(d,s):
    return isqrt(D2*(d*d+4*s*s))

# Reduction to finite ranges:
# Let r=sqrt(x/y), W=2+r+1/r, q=sqrt((x-y)^2+4s^2), and
# alpha=1-1/sqrt(2)<3/10. The incidence matrix B from hubs to leaves
# has 2||B||^2=x+y+q. Compress A to its left and right top singular
# vectors on disjoint supports: the spectral spread is >=2||B||.
# Thus L^2+l^2>=x+y+q, and L+l>=0 by Perron. In particular
# F >= R^2-2(x+y)+s-2h-2p+q; call this lower bound E.
# At h=p=0, E=F0 exactly. Turn 3 proves F0>13s/20 for s>=1;
# when s=0, F0=2y(r-1)>=0.
# Adding h costs at most 1/(2sqrt(x))+1/(2sqrt(y)) in R,
# hence at most W in R^2, so E(h,0)>=F0-W-2.
# Each matching edge adds delta=1/2-alpha*(1/sqrt(x+h)+1/sqrt(y+h)).
# At x>=256, R(h,0)>=sqrt(x)/2 and delta>=9/50.
# Each matching edge therefore increases E by >=16*(9/50)-2>16/25.
# This disposes of h=0 and x>=256 (s=0 requires p>=1).
#
# For h=1, R(0,0)=(sqrt(x)+sqrt(y))*(1-alpha*s/sqrt(x*y)).
# Using q>=x-y and the loss W gives E(1,0)>=2y(r-1)+s-W*(1+3s/5)-2.
# Since s<=y, this is >=y*(2r-1-3W/5)-W-2. For r>=3 this last
# expression increases in y and r: 0<W'<1, and its y-coefficient is
# positive already at r=3. At (r,y)=(20,1) and (3,8) it exceeds 16/25.
#
# Otherwise, y<8 and r<20 is finite; for r<=3 use W<=16/3.
# s>=13 gives E(1,0)>13s/20-W-2>16/25. For s<=12, d=x-y>=72
# gives E(1,0)>=d/2-22/3-11s/5>16/25. If y>=256 and p>=1,
# R(1,0)>=sqrt(y), delta>=1/2-3/(5sqrt(y)); the gain exceeds W+2+16/25.
# Finally, when p=0, the induced graph deleting shared leaves is two
# hub-linked private stars. Its extreme squared eigenvalues are both
# (x+y-2s+1+q')/2, q'=sqrt(d^2+2(x+y-2s)+1). By interlacing,
# F>=q'-(sqrt(x)-sqrt(y))^2-s-1-W*(1+3s/5).
# For r<=3 the subtracted square is <=d/2<=q'/2. For y>=4096,s<=12,
# q'/2>=sqrt(y-s)>63, so F>16/25. If y=0 the connected graph is
# simply a star and F=1. The loops below cover all residual cases.

def exact_f(x,y,s,h,p):
    sizes = [1,1,s,x-s-p,y-s-p,p,p]
    arcs = [(0,2),(1,2),(0,3),(1,4),(0,5),(1,6)]
    if h: arcs.append((0,1))
    live = [i for i,n in enumerate(sizes) if n]
    Q = np.zeros((7,7),dtype=int)
    for i,j in arcs:
        Q[i,j],Q[j,i] = sizes[j],sizes[i]
    if p: Q[5,6]=Q[6,5]=1
    Q=Q[np.ix_(live,live)]
    sz=np.array([sizes[i] for i in live])
    vals=list(np.linalg.eigvalsh(Q*np.sqrt(sz[:,None]/sz[None,:])))
    Q=Q.tolist()
    zeros=sum(max(0,v-1) for v in sizes[2:5])
    pairs=max(0,p-1)
    if zeros: vals.append(0)
    if pairs: vals.extend([-1,1])
    n=x+y-s+2
    m=x+y+h+p
    def above(u):
        k=len(Q)
        A=[[(u if i==j else 0)-D*Q[i][j] for j in range(k)] for i in range(k)]
        prev,neg=1,0
        for i in range(k):
            v=A[i][i]
            assert v
            neg+=(v<0)!=(prev<0)
            for j in range(i+1,k):
                w=A[j][i]
                for t in range(i+1,k):
                    A[j][t]=(v*A[j][t]-w*A[i][t])//prev
            prev=v
        return neg+zeros*(u<0)+pairs*((u<D)+(u< -D))
    def sqbounds(val,rank):
        a=2*floor((D*val-1)/2)+1
        b=a+2
        while above(a)<rank: a-=2
        while above(b)>=rank: b+=2
        a+=D; b+=D
        return (0 if a<=0<=b else min(a*a,b*b)),max(a*a,b*b)
    w=Counter()
    for i,j in arcs:
        if sizes[i]*sizes[j]:
            v=lambda t: (x+h,y+h,2,1,1,2,2)[t]
            w[v(i)*v(j)]+=sizes[i]*sizes[j]
    if p: w[4]+=p
    assert sum(w.values())==m
    lo=hi=0
    for d,e in w.items():
        z=isqrt((D*e)**2//d)
        lo+=z; hi+=z+(z*z*d!=(D*e)**2)
    U,V=sqbounds(max(vals),1),sqbounds(min(vals),n)
    C=(2*m+n)*D2
    return lo*lo+U[0]+V[0]-C,hi*hi+U[1]+V[1]-C

stats=Counter()
exceptions=[]
for y in range(1,4096):
    xmax=max(255 if y<=255 else 0,400*y-1 if y<8 else 0,y+71)
    for x in range(y,xmax+1):
        d=x-y
        small=x<256
        narrow=(x<=9*y and d<=71)
        low_y=(y<8 and x<400*y)
        if not (small or narrow or low_y): continue
        for h in ((0,1) if small else (1,)):
            X,Y=x+h,y+h
            a,b,aa,bb=wt(X),wt(Y),wt(2*X),wt(2*Y)
            step=D//2+aa+bb-a-b
            base=x*a+y*b+h*wt(X*Y)
            for s in range((y if small or low_y else min(y,12))+1):
                p0=int(not(s or h))
                pmax=y-s if small or low_y or y<256 else 0
                if pmax<p0: continue
                stats['residual profiles']+=pmax-p0+1
                r=base+s*(aa+bb-a-b)+p0*step
                q=disc(d,s)
                const=(-2*(x+y)+s-2*h)*D2
                for p in range(p0,pmax+1):
                    spread=r*r+const-2*p*D2+q*D
                    if 25*spread>16*D2:
                        if step>=0 and 2*r*step+step*step>=2*D2:
                            stats['spread']+=pmax-p+1
                            break
                        stats['spread']+=1
                    else:
                        # Delete all shared leaves and both endpoints of each
                        # matching edge. Interlace with the remaining double star.
                        private=-100*D2
                        if h:
                            H=d*d+2*(x+y-2*s-2*p)+1
                            private=(r*r+(-2*(x+y)-s-1-4*p)*D2
                                     +isqrt(H*D2)*D)
                        if 25*private>16*D2:
                            stats['induced double star']+=1
                        else:
                            lo,hi=exact_f(x,y,s,h,p)
                            stats['inertia']+=1
                            if 25*lo<=16*D2:
                                exceptions.append(((x,y,s,h,p),lo,hi,D2))
                    r+=step
print(dict(stats))
assert stats['residual profiles']==stats['spread']+stats['induced double star']+stats['inertia']
print("all profiles not certified above 16/25:",exceptions[:30],"count",len(exceptions))
```
