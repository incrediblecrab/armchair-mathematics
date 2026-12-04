```python
from collections import defaultdict, Counter
from itertools import product
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import numpy as np

def screen():
    # Keep every N=60 profile, not just lex maxima. Every one-loss
    # move is reversible on the finite set of minimum-support packings.
    P = [(a,d,e,h,26-a-d-e-h) for a in range(6) for d in range(27-a)
         for e in range(27-a-d) for h in range(27-a-d-e)
         if a+2*d+3*e+4*h+5*(26-a-d-e-h)==60]
    PS=set(P)
    def nxt(p,k,j):
        q=list(p)
        for t,n in ((k,-1),(j,-1),(k-1,1),(j+1,1)):
            q[t-1]+=n
        return tuple(q)
    eq=defaultdict(dict); ub=defaultdict(dict); keys=[]
    def var(key):
        keys.append(key); return len(keys)-1
    def add(rows,row,v,c):
        if c: rows[row][v]=rows[row].get(v,0)+c
    def E(row,v,c): add(eq,row,v,c)
    def H(row,v,c): add(ub,row,v,c)
    mass={}
    for p in P:
        a=p[0]
        mass[p]=w=var(('mass',p)); E('total',w,1)
        J=[j for j in range(1,6) if p[j-1]]
        K=[k for k in J if k>=2]
        moves={(k,j):nxt(p,k,j) for k in K for j in J if j<5 and
               p[j-1]>int(j==k) and nxt(p,k,j) in PS}
        for k in K:
            E(('shift',p,k),w,-k*p[k-1])
            m=var(('multi',p,k))
            E(('shift',p,k),m,1); H(('two',p,k),m,2)
            if a==5 and k==2: H(('guard',p,k),m,1)
            for j in J:
                l=var(('loss',p,k,j))
                H(('two',p,k),l,-1)
                H(('distinct',p,k,j),l,1); H(('distinct',p,k,j),m,-(p[j-1]-(j==k)))
                if a==5 and k==2 and j==1: H(('guard',p,k),l,-1)
                E(('losses',p,k,j),l,1)
        for (k,j),q in moves.items():
            u=var(('unique',p,k,j))
            E(('shift',p,k),u,1)
            E(('depart',p,k,j),u,-1); E(('arrive',p,k,j),u,-1)
            E(('losses',p,k,j),u,1)
            # Reverse move goes from q with donor j+1 to target k-1.
            b=(p,k,j); r=(q,j+1,k-1)
            if b!=r: E(('reverse',min(b,r),max(b,r)),u,1 if b<r else -1)
        for j in J:
            E(('endpoint',p,j),w,-p[j-1])
            for c0 in product(*(range(1+min(5-j,g*(p[g-1]-(g==j)))) for g in J)):
                if sum(c0)>5-j: continue
                c=dict(zip(J,c0))
                deg=j+sum(c0)
                z=var(('end',p,j,c0)); E(('endpoint',p,j),z,1)
                # Outgoing one-loss shifts using coordinates of this endpoint.
                H(('outcap',p,j,c0),z,-j)
                for (k,t),q in moves.items():
                    if k!=j: continue
                    v=var(('from',p,k,t,c0))
                    E(('depart',p,k,t),v,1); H(('outcap',p,j,c0),v,1)
                    outside=tuple(c.get(g,0) for g in range(1,6) if g not in (k,k-1,t,t+1))
                    E(('endflux',p,k,t,deg,outside),v,1)
                for k in K:
                    if not c[k]: continue
                    H(('incap',p,k,j,c0),z,-c[k])
                    if j==1: E(('exact',p,k,c0),z,-c[k])
                    m=var(('ml',p,k,j,c0))
                    E(('mlinks',p,k,j),m,1)
                    H(('incap',p,k,j,c0),m,1)
                    if j==1: E(('exact',p,k,c0),m,1)
                    if (k,j) not in moves: continue
                    q=moves[k,j]
                    v=var(('to',p,k,j,c0))
                    E(('arrive',p,k,j),v,1); H(('incap',p,k,j,c0),v,1)
                    if j==1: E(('exact',p,k,c0),v,1)
                    outside=tuple(c.get(g,0) for g in range(1,6) if g not in (k,k-1,j,j+1))
                    E(('endflux',q,j+1,k-1,deg,outside),v,-1)
        for k in K:
            for j in J:
                # Match aggregate and endpoint-resolved multi-loss counts.
                lrow=eq.pop(('losses',p,k,j))
                for v in lrow:
                    if keys[v][0]=='loss': E(('mlinks',p,k,j),v,-1)
    def matrix(rows):
        I=[];J=[];V=[];b=[]
        for i,(tag,row) in enumerate(rows.items()):
            for j,x in row.items():
                if x: I.append(i);J.append(j);V.append(x)
            b.append(int(tag=='total'))
        return coo_matrix((V,(I,J)),shape=(len(rows),len(keys))).tocsr(),b
    A,b=matrix(eq); G,h=matrix(ub)
    print('profiles, variables, rows:',len(P),len(keys),A.shape[0]+G.shape[0],flush=True)
    obj=np.zeros(len(keys))
    for p,w in mass.items(): obj[w]=-p[0]
    res=linprog(obj,A_ub=G,b_ub=h,A_eq=A,b_eq=b,bounds=(0,None),method='highs',
                options={'time_limit':200})
    print('status:',res.status,res.message)
    if res.success:
        print('max mean singleton count:',-res.fun)
        print('support:',[(p,round(res.x[w],6)) for p,w in mass.items() if res.x[w]>1.e-7])
screen()
```
