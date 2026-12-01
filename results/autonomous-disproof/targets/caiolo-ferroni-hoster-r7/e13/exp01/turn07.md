```python
from functools import cache
from math import comb
from collections import Counter
import numpy as np

# Remove both dimension bounds in the quadratic screen. Expand in
# [a-A choose i]_q [b-A choose j]_p on each unbounded dimension chart.
def all_dimensions(R,k,A):
    d,m = R-1,(R-1)//2
    probes = {5:[(1,4)],6:[(25,256)]}[R]
    D = (A+d-1)*d
    nodes = range(2,5+D+2)
    N = len(nodes)
    def vec(f):
        return np.array([f(z) for z in nodes],dtype=object)
    @cache
    def G(u,h,z):
        if h==0 or h==u: return 1
        return G(u-1,h-1,z)+z**h*G(u-1,h,z)
    @cache
    def pts(u):
        return vec(lambda z:(z**u-1)//(z-1))
    @cache
    def gv(u,h):
        return vec(lambda z:G(u,h,z))
    @cache
    def span(u,j):
        if j<u:
            return np.zeros(N,dtype=object)
        return (np.array([comb(n,j) for n in pts(u)],dtype=object)
                -sum(gv(u,h)*span(h,j) for h in range(u)))
    def factor(gap,aug):
        h = gap-1+aug
        return [(-1)**(gap+1+i)*comb(h-i,i) for i in range(h//2+1)]
    def plus(out,F,weights):
        for i,c in enumerate(F):
            for j,w in enumerate(weights):
                out[i+j] = out[i+j]+w*c
    @cache
    def boolean(j):
        if not j: return (1,)
        out=[0]*(j//2+1)
        for h in range(j):
            plus(out,boolean(h),[comb(j,h)*w for w in factor(j-h,1)])
        return out

    # Pieces indexed by the span pair of the largest proper flat. Entries in
    # pieces[s,t] are (rank, gamma of sum of F* over spanning flats of that rank).
    pieces,W = {},{}
    for h in range(d+1):
        for u in range(h+1):
            v=h-u
            own=[]
            for j in range(h,min(d+1,h+k)):
                cnt=sum(span(u,l)[:,None]*span(v,j-l)[None,:]
                        for l in range(u,j-v+1))
                if np.any(cnt):
                    own.append((j,[c*cnt for c in boolean(j)]))
            pieces[u,v]=own
            jtop=h+k
            elig=pts(u)[:,None]+pts(v)[None,:]>=jtop
            if jtop<=d and np.any(elig):
                out=[0]*(jtop//2+1)
                for s in range(u+1):
                    for t in range(v+1):
                        wt=gv(u,s)[:,None]*gv(v,t)[None,:]
                        for j,F in pieces[s,t]:
                            assert j<jtop
                            plus(out,F,[w*wt for w in factor(jtop-j,1)])
                own.append((jtop,[c*elig for c in out]))
            g=[0]*(m+1)
            for j,F in own:
                plus(g,F,factor(R-j,0))
            if own:
                W[u,v]=g

    @cache
    def select(base,i,s):
        # q-Vandermonde for choosing an s-space in dimension base+excess.
        z=s-i
        if not 0<=z<=base: return None
        return gv(base,z)*vec(lambda q:q**(i*(base-z)))
    labels=[(a,0) for a in range(2,A)]+[(A,i) for i in range(d+1)]
    def newton(z):
        out=z.copy()
        tail=z[3:]
        for l in range(3,len(z)):
            out[l]=tail[0]
            tail=tail[1:]-tail[:-1]
        return out

    hist=Counter()
    bad=Counter()
    first={}
    for ia,(a,i) in enumerate(labels):
        for b,j in labels[:ia+1]:
            if i+j>d or a+b+k<R: continue
            da=(a+i-1)*d
            db=(b+j-1)*d
            g=np.zeros((da+5,db+5,m+1),dtype=object)
            for (s,t),f in W.items():
                l,r=select(a,i,s),select(b,j,t)
                if l is None or r is None: continue
                wt=l[:da+5,None]*r[None,:db+5]
                for ix,c in enumerate(f):
                    if isinstance(c,np.ndarray):
                        g[:,:,ix]+=wt*c[:da+5,:db+5]
                    elif c:
                        g[:,:,ix]+=wt*c
            if (a,b,i,j,R,k)==(2,2,0,0,5,1):
                assert tuple(g[0,2])==(22,333,190)
            co=newton(newton(g).swapaxes(0,1)).swapaxes(0,1)
            assert not np.any(co[-1]) and not np.any(co[:,-1])
            co=co[:-1,:-1]
            feasible=np.ones(co.shape[:2],dtype=bool)
            if i==0 and j==0:
                feasible[:3,:3]=pts(a)[:3,None]+pts(b)[None,:3]>=R
            strict=np.zeros_like(feasible)
            if i==0 and j==0: strict[:4,:4]=True
            strict &= feasible
            active=np.any(co!=0,axis=2)&feasible
            mult=1 if (a,i)==(b,j) else 2
            hist["dimension coefficient slots"]+=mult
            hist["strict chart anchors"]+=mult*int(strict.sum())
            hist["nonzero tensor terms"]+=mult*int(active.sum())
            vals=[co[:,:,0],co[:,:,m]]
            for l,(n,e) in enumerate(probes,1):
                vals.append(sum((-1)**(s+l)*n**s*e**(m-s)*co[:,:,s]
                                for s in range(m+1)))
            for ix,val in enumerate(vals):
                fail=((val<0)&active)|((val<=0)&strict)
                if np.any(fail):
                    bad[ix]+=mult*int(fail.sum())
                    s,t=np.argwhere(fail)[0]
                    first.setdefault(ix,(a,i,b,j,int(s),int(t),tuple(co[s,t])))
    print("R,k,dimension anchor, totals, failed signs, first failure:",
          R,k,A,dict(hist),dict(bad),first,flush=True)

for R in (5,6):
    for k in range(1,R-2):
        all_dimensions(R,k,4)
```
