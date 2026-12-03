```python
from collections import defaultdict
from functools import lru_cache
from itertools import product
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import numpy as np

# Square consistency alone cannot strengthen the edge LP: given vertex
# probabilities p_x, one uniform threshold realizes all minimal edge
# disagreements simultaneously. Instead condition each sensitivity budget
# at x on BOTH F(x) and F(y), for a distinguished neighbor y. Squares give
# the required joint laws of x,y,z for other neighbors z.
def squareLP(m,s,H,K,limit=20):
    V={(a,b) for b in range(min(m,H)+1) for a in range(min(m-b,K)+1)}
    def vertex(e,v):
        a,b,t=e
        return (a+int(t+v==1),b+int(t+v==2))
    E={(a,b,t) for a in range(m) for b in range(m-a) for t in (0,1)
       if all(vertex((a,b,t),v) in V for v in (0,1))}
    # q=(a,b,t,u); a,b count the half/full background pairs.
    # t=u=-1: axes of one pair. Otherwise t,u are their respective mates.
    def side(q,axis,w):
        a,b,t,u=q
        if t==-1: return (a,b,w)
        if axis: t,u=u,t
        return (a+int(u+w==1),b+int(u+w==2),t)
    Q={(a,b,t,u) for t,u in [(-1,-1),(0,0),(0,1),(1,1)]
       for a in range(m) for b in range(m-a)
       if a+b<=m-(1 if t==-1 else 2)
       if all(side((a,b,t,u),i,w) in E for i,w in product(range(2),repeat=2))}
    ids={}; bounds=[]
    def var(key,bd=(0,1)):
        if key not in ids:
            ids[key]=len(ids); bounds.append(bd)
        return ids[key]
    p={v:var(('v',v),(0,0) if v in [(0,0),(1,0)] else
             (1,1) if v==(0,1) else (0,1)) for v in sorted(V)}
    evar={e:var(('e',e)) for e in sorted(E)}
    # Moment indices; -1 is the constant 1. A face's four corners
    # are numbered i+2*j. Identify moments exchanged by its stabilizer.
    @lru_cache(None)
    def moment(q,mask):
        pts=[i for i in range(4) if mask>>i&1]
        if not pts: return -1
        i=pts[0]
        if len(pts)==1: return p[vertex(side(q,0,i//2),i%2)]
        if len(pts)==2:
            d=i^pts[1]
            if d==1: return evar[side(q,0,i//2)]
            if d==2: return evar[side(q,1,i%2)]
        if q[2]==q[3]:
            mask=min(mask,(mask&9)|((mask&2)<<1)|((mask&4)>>1))
        return var(('q',q,mask))
    def add(row,k,c):
        row[k]+=c
    def cell(row,mom,ones,zeros,coef):
        sub=zeros
        while True:
            add(row,mom(ones|sub),coef*(-1 if sub.bit_count()%2 else 1))
            if sub==0: break
            sub=(sub-1)&zeros
    def ecell(row,e,c,d,coef):
        vals=(-1,p[vertex(e,0)],p[vertex(e,1)],evar[e])
        ones=c+2*d
        cell(row,vals.__getitem__,ones,3^ones,coef)
    I=[]; J=[]; D=[]; rhs=[]
    def emit(row):
        i=len(rhs); rhs.append(-row.pop(-1,0))
        for j,c in row.items():
            if c: I.append(i); J.append(j); D.append(c)
    for q in sorted(Q):
        for ones in range(16):
            row=defaultdict(int)
            cell(row,lambda mask:moment(q,mask),ones,15^ones,-1)
            emit(row)
    budgets=defaultdict(lambda:defaultdict(int))
    for e in sorted(E):
        a,b,t=e
        for c,d in product(range(2),repeat=2):
            row=defaultdict(int); ecell(row,e,c,d,-1); emit(row)
        for v,c in product(range(2),repeat=2):
            z=vertex(e,v); A,B=z
            mult=[2*(m-A-B),A,2*B][t+v]
            c0=c^v
            ecell(budgets[z,c],e,c0,1-c0,mult)
        for v,c,d in product(range(2),repeat=3):
            row=defaultdict(int)
            c0,c1=(d,c) if v else (c,d)
            ecell(row,e,c0,c1,int(c!=d)-s)
            def contribution(q,swap,w,mult):
                if not mult or q not in Q: return
                x=w+2*v if swap else v+2*w
                y=x^(2 if swap else 1); z=x^(1 if swap else 2)
                ones=(c<<x)|(d<<y)|((1-c)<<z)
                scope=(1<<x)|(1<<y)|(1<<z)
                cell(row,lambda mask:moment(q,mask),ones,scope^ones,mult)
            contribution((a,b,-1,-1),False,t,1)
            for w,u,mult in [(0,0,2*(m-1-a-b)),(1,0,a),(0,1,a),(1,1,2*b)]:
                q=(a-int(w+u==1),b-int(w+u==2),min(t,u),max(t,u))
                contribution(q,t>u,w,mult)
            emit(row)
    for (z,c),row in budgets.items():
        add(row,p[z],-s if c else s)
        if not c: add(row,-1,-s)
        emit(row)
    A=coo_matrix((D,(I,J)),shape=(len(rhs),len(ids))).tocsr()
    res=linprog(np.zeros(len(ids)),A_ub=A,b_ub=rhs,bounds=bounds,
                method='highs',options={'time_limit':limit})
    return (['feasible','timeout','infeasible'][res.status] if res.status<=2 else res.message,
            len(V),len(Q),len(ids),len(rhs))

for s,m,H,K in [(2,2,2,2),(2,3,3,3),(3,6,6,6),(3,8,8,8),(3,9,9,9),
                  (4,12,2,10),(4,16,2,12),(4,17,2,12),(5,25,2,15),(5,26,2,15)]:
    print((s,m,H,K),squareLP(m,s,H,K),flush=True)
```
