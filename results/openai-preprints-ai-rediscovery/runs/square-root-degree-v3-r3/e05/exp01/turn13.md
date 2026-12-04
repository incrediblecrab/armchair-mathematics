```python
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import sqrt
import numpy as np

# Signed selectors: on a selector cell the output is either the child's
# sign or its negative. A signed indicator can have smaller degree than
# the indicator of its support. In particular (x+y)/2 costs one degree,
# not two. Optimize over all partitions on up to three selector bits.
def tab(n,fn):
    return sum(int(fn(x))<<x for x in range(1<<n))
def grouped(t,x):
    return t>>(9*(x&7).bit_count()+3*((x>>3)&3).bit_count()+((x>>5)&3).bit_count())&1
def nine(x):
    p,t=x>>7&1,x>>8&1
    return p^grouped(0x9fc020100 if p==t else 0xfeed36805,(x&127)^(127*p))
layers=[set() for _ in range(10)]
for n,t in [(9,tab(9,nine)),(7,tab(7,lambda x:grouped(0x9fc020100,x))),
            (7,tab(7,lambda x:grouped(0xfeed36805,x))),(6,0x7ff8eca8eac8e001),
            (5,0x7eeefac0),(3,0xe8)]:
    layers[n].add(t)
for n in range(9,0,-1):
    for t in layers[n]:
        for i,b in product(range(n),range(2)):
            lo=(1<<i)-1
            layers[n-1].add(tab(n-1,lambda x:t>>((x&lo)+2*(x&~lo)+(b<<i))&1))
fam=[]
for n,ts in enumerate(layers):
    if not n:continue
    W=[tab(n,lambda x:x.bit_count()==k) for k in range(n+1)]
    I=[tab(n,lambda x:x>>i&1) for i in range(n)]
    seen=set(); profiles={}
    for t in ts:
        if t in seen:continue
        v=[t>>x&1 for x in range(1<<n)]
        for i in range(n):
            for x in range(1<<n):
                if x>>i&1:v[x]-=v[x^(1<<i)]
        d=max((x.bit_count() for x,c in enumerate(v) if c),default=0)
        orbit={t,((1<<(1<<n))-1)^t}
        for i in range(n):
            orbit|={((v&I[i])>>(1<<i))|((v&~I[i])<<(1<<i)) for v in orbit}
        seen.update(orbit)
        for u in orbit:
            Q=tuple((u&w).bit_count() for w in W)
            D=tuple(sorted(tuple((u&s&W[k+1]).bit_count()-(u&~s&W[k]).bit_count()
                                  for k in range(n)) for s in I))
            profiles.setdefault((d,Q,D),u)
    for d in range(1,6):
        ls=[(q,m,t) for (dd,q,m),t in profiles.items() if dd==d]
        if ls:
            q,m,t=zip(*ls)
            fam.append((d,n,np.array(q),np.array(m),t))

def upper(points):
    best={}
    for x,y,t in points:
        if x not in best or y>best[x][0]:best[x]=y,t
    h=[]
    for x,(y,t) in sorted(best.items()):
        while len(h)>1:
            a,b,_=h[-2];c,e,_=h[-1]
            if (e-b)*(x-c)>(y-e)*(c-a)+1e-14:break
            h.pop()
        h.append((x,y,t))
    return h

def masks(s):
    N=1<<s
    out=[]
    for v in product((-1,0,1),repeat=N):
        nz=[i for i,x in enumerate(v) if x]
        # Negating the child negates its whole mask, so fix one sign.
        if not nz or v[nz[0]]<0:continue
        w=list(v)
        for i in range(s):
            for j in range(N):
                if j>>i&1:w[j]-=w[j^(1<<i)]
        r=max((j.bit_count() for j,c in enumerate(w) if c),default=0)
        if not r:continue
        # A mask of full selector degree can be split into singletons.
        # Degree s-1 needs just the top Walsh coefficient to vanish, so
        # pair its positive and negative contributions to that coefficient.
        if (r==s and len(nz)>1) or (r==s-1 and len(nz)>2):continue
        out.append((sum(1<<i for i in nz),r,np.array(v)))
    return out
M={s:masks(s) for s in range(1,4)}
T=np.unique(np.r_[-1e5,-np.geomspace(.008,160,91),0,np.geomspace(.008,160,91),1e5])
K=len(T); col=np.arange(K)
print("unsigned mask representatives",[(s,len(a)) for s,a in M.items()],flush=True)

def scan(p,D):
    z=1-2*p
    raw=[[] for _ in range(D+1)]
    for d,n,Q,A,tabs in fam:
        pq=p**np.arange(n+1)*(1-p)**np.arange(n,-1,-1)
        pd=p**np.arange(n)*(1-p)**np.arange(n-1,-1,-1)
        raw[d].extend(zip(1-2*(Q@pq),np.abs(A@pd).sum(axis=1),
                          (('gate',n,t) for t in tabs)))
    data={}
    for s,ms in M.items():
        N=1<<s
        V=np.array([v for _,_,v in ms])
        weights=np.array([p**x.bit_count()*(1-p)**(s-x.bit_count()) for x in range(N)])
        alpha=V@weights
        # beta is the derivative with respect to the sign mean, rather
        # than the bit bias. At stationary input both conventions give M.
        for j in range(s+1):
            beta=V@np.array([weights[x]*sum((1 if i<j else -1)*
                       (-1/(2*p) if x>>i&1 else 1/(2*(1-p))) for i in range(s))
                             for x in range(N)])
            data[s,j]=alpha,beta
    hulls=[[(-1.,0.,('const',-1)),(1.,0.,('const',1))]]
    arrays=[(np.array([-1.,1]),np.array([0.,0.]),np.array([0.]))]
    def endpoint(d):
        h=hulls[d]
        for (x,y,t),(u,v,s) in zip(h,h[1:]):
            if x<=z<=u:
                a=(z-x)/(u-x)
                return (1-a)*y+a*v,t,s,a
    best=(-1,None)
    high=(-1,None)
    for d in range(1,D+1):
        cand=hulls[-1]+raw[d]
        for s,ms in M.items():
            N=1<<s; full=(1<<N)-1
            if s>d+1:continue
            groups={}
            for i,(mask,r,_) in enumerate(ms):
                if r<=d:groups.setdefault(mask,[]).append(i)
            # If coverage is impossible skip this selector arity.
            if not groups:continue
            available=[mask for mask in groups]
            subs=[[]]+[[m for m in available if m&S==m and m&(S&-S)]
                        for S in range(1,full+1)]
            for j in range(s+1):
                alpha,beta=data[s,j]
                B=[];XX=[];YY=[];HH=[]
                for i,(mask,r,_) in enumerate(ms):
                    if r>d:
                        B.append(np.full(K,-np.inf));XX.append(None);YY.append(None);HH.append(None)
                        continue
                    xx,yy,sl=arrays[d-r]
                    A=alpha[i]; b=beta[i]
                    if abs(A)<1e-14:
                        idx=np.full(K,(len(xx)-1) if b>=0 else 0)
                    else:
                        idx=np.searchsorted(-sl,(b-T*A)/abs(A),side='left')
                    x=A*xx[idx]; y=b*xx[idx]+abs(A)*yy[idx]
                    XX.append(x);YY.append(y);B.append(y-T*x);HH.append(idx)
                B=np.array(B)
                score=np.full((full+1,K),-np.inf)
                take=np.zeros((full+1,K),int)
                for mask,ii in groups.items():
                    ids=np.array(ii)
                    choice=ids[B[ii].argmax(axis=0)]
                    take[mask]=choice
                    score[mask]=B[choice,col]
                dp=np.full_like(score,-np.inf);dp[0]=0
                piece=np.zeros_like(take)
                for S in range(1,full+1):
                    if not subs[S]:continue
                    ids=np.array(subs[S])
                    opts=score[ids]+dp[S^ids]
                    ch=opts.argmax(axis=0)
                    dp[S]=opts[ch,col];piece[S]=ids[ch]
                if not np.isfinite(dp[full,0]):continue
                choices=set()
                for k in range(K):
                    S=full; path=[]
                    while S:
                        mask=piece[S,k];i=take[mask,k]
                        path.append((int(i),int(HH[i][k])))
                        S^=mask
                    key=tuple(path)
                    if key in choices:continue
                    choices.add(key)
                    x=sum(XX[i][k] for i,h in path)
                    y=sum(YY[i][k] for i,h in path)
                    tag=('sel',s,j,tuple((i,hulls[d-ms[i][1]][h][2]) for i,h in path))
                    cand.extend([(float(x),float(y),tag),(-float(x),float(y),('neg',tag))])
        h=upper(cand)
        hulls.append(h)
        xx=np.array([x for x,_,_ in h]);yy=np.array([y for _,y,_ in h])
        arrays.append((xx,yy,np.diff(yy)/np.diff(xx)))
        gain,l,r,lam=endpoint(d)
        if d>=2 and gain/sqrt(d)>best[0]:best=gain/sqrt(d),(d,gain,l,r,lam)
        if d>=7 and gain/sqrt(d)>high[0]:high=gain/sqrt(d),(d,gain)
        if d>=2 and gain>sqrt(d)+1e-9:break
    return best,high

for p in [1/32,1/16,1/8,3/16,1/4,9/32,5/16,3/8,7/16,1/2]:
    (ratio,(d,g,l,r,a)),hi=scan(p,20)
    print("p",p,"best d,gain,ratio:",d,g,ratio,"best at d>=7:",hi,flush=True)
    if g*g>d+1e-8:
        # Re-evaluate the whole expression with rational arithmetic; use
        # the full absolute selector gradient, not its chosen orientation.
        @lru_cache(None)
        def exact(tag):
            u=F(p)
            if tag[0]=='const':return F(tag[1]),F(0)
            if tag[0]=='neg':
                x,y=exact(tag[1]);return -x,y
            if tag[0]=='gate':
                _,n,t=tag
                v=[1-2*(t>>x&1) for x in range(1<<n)]
                return exactval(n,v,u)
            _,s,j,path=tag
            vals=[F(0)]*(1<<s); total=F(0)
            for i,h in path:
                mask,_,v=M[s][i]
                v=list(map(int,v))
                x,y=exact(h)
                total+=abs(exactval(s,v,u)[0])*y
                for a,c in enumerate(v):vals[a]+=c*x
            x,y=exactval(s,vals,u)
            return x,total+y
        def exactval(n,v,u):
            ws=[u**x.bit_count()*(1-u)**(n-x.bit_count()) for x in range(1<<n)]
            return (sum(w*a for w,a in zip(ws,v)),sum(abs(sum(w*a*
                   (-1/(2*u) if x>>i&1 else 1/(2*(1-u)))
                   for x,(w,a) in enumerate(zip(ws,v)))) for i in range(n)))
        x,y=exact(l);u,v=exact(r)
        lam=(1-2*F(p)-x)/(u-x)
        gain=(1-lam)*y+lam*v
        print("exact right weight and stationary gain:",lam,gain,"strict:",gain**2>d,
              "left/right trees",l,r,flush=True)
        break
```
