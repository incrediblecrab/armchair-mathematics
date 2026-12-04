```python
from itertools import product
from collections import defaultdict
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def reversible_screen(p):
    # Average over a component of minimum-support, lex-maximal packings
    # connected by unique-loss shifts from size k to size k-1.
    J=[j for j in range(1,6) if p[j-1]]
    K=[j for j in J if j>=2]
    eq=defaultdict(dict); ub=defaultdict(dict); rhs={}; keys=[]
    def var(key):
        keys.append(key); return len(keys)-1
    def add(rows,row,v,c):
        if c: rows[row][v]=rows[row].get(v,0)+c
    def E(row,v,c): add(eq,row,v,c)
    def H(row,v,c): add(ub,row,v,c)
    for k in K:
        rhs['shifts',k]=k*p[k-1]
        m=var(('multi',k))
        E(('shifts',k),m,1); H(('two',k),m,2)
        if p[0]==5 and k==2: H(('guard',k),m,1)
        for j in J:
            l=var(('multiLoss',k,j))
            H(('two',k),l,-1)
            if j==1 and p[0]==5 and k==2: H(('guard',k),l,-1)
            H(('distinct',k,j),l,1); H(('distinct',k,j),m,-(p[j-1]-(k==j)))
            row=('edges',k,j)
            add(eq if j==1 else ub,row,l,1)
            if j<k:
                w=var(('unique',k,j))
                E(('shifts',k),w,1); add(eq if j==1 else ub,row,w,1)
                if j==k-1:
                    E(('out',k),w,-1); E(('in',j),w,-1)
    for j in J:
        rhs['blocks',j]=p[j-1]
        # c[g] counts all false exterior neighbors of the true endpoint
        # along coordinates of g-blocks; it counts exact losses for j=1.
        for c0 in product(*(range(1+min(5-j,g*(p[g-1]-(g==j)))) for g in J)):
            if sum(c0)>5-j: continue
            c=dict(zip(J,c0))
            deg=j+sum(c0)
            for u in range(1+(j if j>=2 and j-1 in J else 0)):
                for v in range(1+c.get(j+1,0)):
                    z=var(('endpoint',j,c0,u,v))
                    E(('blocks',j),z,1)
                    E(('out',j),z,u); E(('in',j),z,v)
                    for k in K: add(eq if j==1 else ub,('edges',k,j),z,-c[k])
                    # Reversal bijects shifts with the same true endpoint.
                    # Its degree within the (unchanged) support is invariant,
                    # as are all counts in donor classes outside {k-1,k}.
                    for k,coef in ((j,u),(j+1,-v)):
                        if coef:
                            tag=(k,deg,tuple(c[g] for g in J if g not in (k-1,k)))
                            E(('flux',tag),z,coef)
    def matrix(rows):
        I=[];A=[];B=[];b=[]
        for i,(r,d) in enumerate(rows.items()):
            for k,v in d.items():
                if v: I.append(i);A.append(k);B.append(v)
            b.append(rhs.get(r,0))
        return coo_matrix((B,(I,A)),shape=(len(rows),len(keys))).tocsr(),b
    A,b=matrix(eq); G,h=matrix(ub)
    res=linprog([0]*len(keys),A_ub=G,b_ub=h,A_eq=A,b_eq=b,bounds=(0,None),method='highs')
    return res.status, ([(k,round(x,3)) for k,x in zip(keys,res.x) if x>1e-7 and k[0]=='unique'] if res.success else [])

for a in range(6):
    for d in range([22,20,18,16,13,10][a]+1):
        for e in range(27-a-d):
            for h in range(27-a-d-e):
                t=26-a-d-e-h
                if a+2*d+3*e+4*h+5*t==60 and 2*d<=10+5*a:
                    p=(a,d,e,h,t)
                    print(p,reversible_screen(p),flush=True)
```
