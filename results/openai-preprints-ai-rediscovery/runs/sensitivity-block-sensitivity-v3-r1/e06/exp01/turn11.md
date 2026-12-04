```python
from fractions import Fraction as Q
from scipy.optimize import linprog
import numpy as np

def certificate(p):
    # For a profile-preserving pair -> singleton repair the true donor
    # endpoint becomes a singleton endpoint of the reversed repair.
    # Its h exterior edges in blocks of size >=3 are literally unchanged.
    J=[i for i in range(1,6) if p[i-1]]
    cols=[]; eq={}; le={}; rhs={}
    def col(tag,e=(),g=()):
        i=len(cols); cols.append(tag)
        for rows,terms in ((eq,e),(le,g)):
            for r,c in terms:
                rows.setdefault(r,{})[i]=c
    for k in J:
        if k<2: continue
        r=('shifts',k); rhs[r]=k*p[k-1]
        multi=('twice',k)
        guard=[('guard',1)] if k==2 and p[0]==5 else []
        col(('M',k),[(r,1)],[(multi,2)]+guard)
        for j in J:
            if j==5 or (j==k and p[j-1]==1): continue
            cap=('cap',j,(k>=3) if j<=2 else None)
            col(('L',k,j),[],[(cap,1),(multi,-1)]+
                ([('guard',-1)] if guard and j==1 else []))
            if j<k and k!=2:
                col(('U',k,j),[(r,1)],[(cap,1)])
    for h in range(4):
        col(('U2',h),[(('shifts',2),1)],
            [(('cap',1,False),1),(('from',h),1),(('to',h),1)])
    for j in J:
        if j>2:
            rhs['cap',j,None]=(5-j)*p[j-1]
            continue
        rhs['blocks',j]=p[j-1]
        for h in range(6-j):
            extra=[]
            if h<4: extra=[(('from',h),-2)] if j==2 else [(('to',h),-(4-h))]
            col(('n',j,h),[(('blocks',j),1)],
                [(('cap',j,False),-(5-j-h)),(('cap',j,True),-h)]+extra)
    rows=list(eq)+list(le)
    def matrix(d):
        a=np.zeros((len(d),len(cols)),dtype=int)
        for i,row in enumerate(d.values()):
            for j,c in row.items(): a[i,j]=c
        return a
    A=matrix(eq); G=matrix(le)
    T=np.vstack([A,-A,G])
    b=np.array([rhs.get(r,0) for r in list(eq)*2+list(le)])
    n=len(eq); b[n:2*n]*=-1
    res=linprog(np.ones(len(b)),A_ub=-T.T,b_ub=np.zeros(len(cols)),
                A_eq=[b],b_eq=[-1],method='highs')
    if not res.success: return None
    y=[Q(x).limit_denominator(10000) for x in res.x]
    assert all(t>=0 for t in y)
    assert sum(t*int(c) for t,c in zip(y,b))==-1
    assert all(sum(y[i]*int(T[i,j]) for i in np.flatnonzero(T[:,j]))>=0 for j in range(len(cols)))
    v=[y[i]-y[n+i] for i in range(n)]+y[2*n:]
    from math import lcm
    D=lcm(*(x.denominator for x in v))
    return -D,[(r,int(x*D)) for r,x in zip(rows,v) if x]

for a in (3,4,5):
    for d in range([22,20,18,16,13,10][a]+1):
        for e in range(27-a-d):
            for h in range(27-a-d-e):
                t=26-a-d-e-h
                if a+2*d+3*e+4*h+5*t==60 and 2*d<=10+5*a:
                    p=(a,d,e,h,t)
                    print(p,certificate(p),flush=True)
```
