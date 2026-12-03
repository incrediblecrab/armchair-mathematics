```python
from collections import defaultdict
from functools import lru_cache
from itertools import product
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Unpin the full-pair vertex and maximize its 1-marginal. This LP is
# always feasible. If the optimum is <1, round the dual and verify a
# strict separation of the ORIGINAL pinned system in integer arithmetic.
def probe(s,m,H,K,seconds=12):
    V={(a,b) for b in range(min(m,H)+1) for a in range(min(m-b,K)+1)}
    def end(e,v):
        a,b,t=e
        return (a+int(t+v==1),b+int(t+v==2))
    E={(a,b,t) for a,b in V for t in (0,1) if a+b<m
       and all(end((a,b,t),v) in V for v in (0,1))}
    def side(q,i,w):
        a,b,t,u=q
        if t==-1: return (a,b,w)
        if i: t,u=u,t
        return (a+int(u+w==1),b+int(u+w==2),t)
    Q={(a,b,t,u) for a,b in V for t,u in [(-1,-1),(0,0),(0,1),(1,1)]
       if a+b<=m-(1 if t==-1 else 2)
       and all(side((a,b,t,u),i,w) in E for i,w in product(range(2),repeat=2))}
    ids={}; bd=[]
    def var(key,hi=1):
        ids[key]=len(bd); bd.append((0,hi)); return ids[key]
    p={v:var(('p',v),int(v not in [(0,0),(1,0)])) for v in sorted(V)}
    evar={e:var(('e',e)) for e in sorted(E)}
    @lru_cache(None)
    def mom(q,mask):
        pts=[i for i in range(4) if (mask>>i)&1]
        if not pts: return -1
        i=pts[0]
        if len(pts)==1: return p[end(side(q,0,i//2),i%2)]
        if len(pts)==2:
            d=i^pts[1]
            if d==1: return evar[side(q,0,i//2)]
            if d==2: return evar[side(q,1,i%2)]
        if q[2]==q[3]: mask=min(mask,(mask&9)|((mask&2)<<1)|((mask&4)>>1))
        key=('q',q,mask)
        return ids[key] if key in ids else var(key)
    def cell(r,moment,ones,zeros,coef):
        sub=zeros
        while True:
            r[moment(ones|sub)]+=coef*(-1 if sub.bit_count()%2 else 1)
            if not sub: break
            sub=(sub-1)&zeros
    def ec(r,e,c,d,coef):
        a=c+2*d
        cell(r,(-1,p[end(e,0)],p[end(e,1)],evar[e]).__getitem__,a,3^a,coef)
    rows=[]; rhs=[]
    def emit(r):
        rhs.append(-r.pop(-1,0)); rows.append([(k,c) for k,c in r.items() if c])
    for q in sorted(Q):
        for a in range(16):
            r=defaultdict(int); cell(r,lambda z:mom(q,z),a,15^a,-1); emit(r)
    budgets=defaultdict(lambda:defaultdict(int))
    for e in sorted(E):
        a,b,t=e
        for c,d in product(range(2),repeat=2):
            r=defaultdict(int); ec(r,e,c,d,-1); emit(r)
        for v,c in product(range(2),repeat=2):
            z=end(e,v); A,B=z
            ec(budgets[z,c],e,c^v,1-(c^v),(2*(m-A-B),A,2*B)[t+v])
        for v,c,d in product(range(2),repeat=3):
            r=defaultdict(int)
            ec(r,e,*((d,c) if v else (c,d)),int(c!=d)-s)
            def contrib(q,swap,w,n):
                if not n or q not in Q: return
                x=w+2*v if swap else v+2*w
                y=x^(2 if swap else 1); z=x^(1 if swap else 2)
                ones=(c<<x)|(d<<y)|((1-c)<<z)
                scope=(1<<x)|(1<<y)|(1<<z)
                cell(r,lambda h:mom(q,h),ones,scope^ones,n)
            contrib((a,b,-1,-1),False,t,1)
            for w,u,n in [(0,0,2*(m-1-a-b)),(1,0,a),(0,1,a),(1,1,2*b)]:
                contrib((a-int(w+u==1),b-int(w+u==2),min(t,u),max(t,u)),t>u,w,n)
            emit(r)
    for (z,c),r in budgets.items():
        r[p[z]]+=-s if c else s
        if not c: r[-1]-=s
        emit(r)
    ii=[]; jj=[]; dd=[]
    for i,rr in enumerate(rows):
        for j,d in rr: ii.append(i); jj.append(j); dd.append(d)
    A=coo_matrix((dd,(ii,jj)),shape=(len(rhs),len(bd))).tocsr()
    obj=np.zeros(len(bd)); witness=p[0,1]; obj[witness]=-1
    res=linprog(obj,A_ub=A,b_ub=rhs,bounds=bd,method='highs',
                options={'time_limit':seconds})
    if not res.success: return ('unknown',res.message[:45])
    if -res.fun>=1-1e-8: return ('numeric-feas',)
    # For Av<=h with bounds, show min_z wAz > wh for integer w>=0.
    pinned=bd.copy(); pinned[witness]=(1,1)
    for scale in [10**5,10**8,10**11,10**14]:
        w=[max(0,round(float(-d)*scale)) for d in res.ineqlin.marginals]
        coeff=[0]*len(bd); rh=0
        for wi,rr,h in zip(w,rows,rhs):
            if wi:
                rh+=wi*h
                for j,d in rr: coeff[j]+=wi*d
        gap=sum(min(d*lo,d*hi) for d,(lo,hi) in zip(coeff,pinned))-rh
        if gap>0:
            return ('cert-infeas',round(-res.fun,8),sum(x>0 for x in w),gap,scale)
    return ('uncertified',-res.fun)

start=monotonic()
for s in [2,3,4,5,6,8,10,14,20,30]:
    m=s*s+1 if s>=4 else {2:3,3:8}[s]
    for H in [1,2]:
        if monotonic()-start>255: break
        print((s,m,H,2*s+3),probe(s,m,H,2*s+3),flush=True)

for s in [3,4,5,6,8,10]:
    if monotonic()-start>255: break
    lo=s; hi=2*s*s+1
    # Lower endpoint means only numerical feasibility, upper endpoint
    # has an integer certificate. Check both endpoints explicitly.
    while hi-lo>1 and monotonic()-start<255:
        mid=(lo+hi)//2
        q=probe(s,mid,2,2*s+3)
        if q[0]=='cert-infeas': hi=mid
        elif q[0]=='numeric-feas': lo=mid
        else: break
    print("bracket",s,lo,probe(s,lo,2,2*s+3),hi,probe(s,hi,2,2*s+3),flush=True)
```
