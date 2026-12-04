```python
from collections import Counter, defaultdict, deque
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from math import comb
from time import monotonic

def marked(p, R, seconds=25):
    # Sample a packing uniformly in a component of profile-preserving
    # repairs, then a uniform coordinate i of a uniform k-block.
    # Condition on multiple loss (j=0), or mark the unique lost j-block.
    J=[k for k in range(1,6) if p[k-1]]
    ids={}; E=defaultdict(list); H=defaultdict(list); rhs={}
    def var(key):
        if key not in ids: ids[key]=len(ids)
        return ids[key]
    def add(rows,key,v,c):
        if c: rows[key].append((v,c))
    def edit(o,old=None,new=None):
        a=list(o)
        if old is not None: a.remove(old)
        if new is not None: a.append(new)
        return tuple(sorted(a))
    def insert(o,k,r):
        return edit(o,new=(k,r)) if r else o
    for k in J:
        if k<2: continue
        for j in [0]+[z for z in J if z<k]:
            name=(k,j)
            m=var(('mass',name))
            add(E,('mass',k),m,1);rhs['mass',k]=1
            rest={z:p[z-1]-(k==z)-(j==z) for z in J}
            # b records bit i, r the other occupied donor bits, t the
            # occupied target bits. o contains the other nonempty blocks.
            def coarse(x):
                b,r,t,o=x
                return b,r,insert(o,j,t)
            def underlying(y):
                b,r,o=y
                return insert(o,k,b+r)
            def adj(x):
                b,r,t,o=x
                yield (1-b,r,t,o),1
                if r: yield (b,r-1,t,o),r
                if r<k-1: yield (b,r+1,t,o),k-1-r
                if t: yield (b,r,t-1,o),t
                if t<j: yield (b,r,t+1,o),j-t
                counts=Counter(o)
                for z in J:
                    n=rest[z]-sum(v for (g,h),v in counts.items() if z==g)
                    if n: yield (b,r,t,insert(o,z,1)),n*z
                for (g,h),n in counts.items():
                    yield (b,r,t,edit(o,(g,h),(g,h-1) if h>1 else None)),n*h
                    if h<g:
                        yield (b,r,t,edit(o,(g,h),(g,h+1))),n*(g-h)
            root=(0,0,0,())
            V={root}; Q=deque([root])
            while Q:
                for y,_ in adj(Q.popleft()):
                    if y in V: continue
                    s=underlying(coarse(y))
                    if len(s)<=2 or sum(r for _,r in s)<=R:
                        V.add(y); Q.append(y)
            def Z(x): return var(('value',name,x))
            def F(x,y): return var(('cross',name,x,y))
            def rev(x): return (1-x[0],x[2],x[1],x[3])
            # Fraction of the target-forgotten orbit represented by x.
            def fraction(x):
                if not j: return 1,1
                b,r,t,o=coarse(x)[0],coarse(x)[1],x[2],coarse(x)[2]
                n=p[j-1]
                occ=Counter(h for g,h in o if g==j)
                return (occ[t] if t else n-sum(occ.values())),n
            for x in sorted(V):
                v=Z(x); X=coarse(x); s=underlying(X)
                num,den=fraction(x)
                akey=('average',k,X)
                # All rows for k use a common denominator by scaling only
                # at the matrix assembly; the semantic weights are rational.
                add(E,akey,v,num/den)
                if j==0: add(E,akey,var(('base',s)),-1)
                add(H,('bound',name,x),v,1);add(H,('bound',name,x),m,-1)
                if len(s)<=1:
                    bval=int(bool(s) and s[0][0]==s[0][1])
                    add(E,('pin',name,x),v,1);add(E,('pin',name,x),m,-bval)
                b,r,t,o=x
                if j and b and not r:
                    if t and not o: hit=0
                    elif not t and len(o)==1: hit=int(o[0][0]==o[0][1])
                    else: hit=None
                    if hit is not None:
                        add(E,('repair',name,x),v,1)
                        add(E,('repair',name,x),m,-hit)
                if j==k-1 and rev(x) in V and x<rev(x):
                    add(E,('rev',name,x),v,1)
                    add(E,('rev',name,x),Z(rev(x)),-1)
                row1=('one',name,x);row0=('zero',name,x)
                add(H,row1,v,-5);add(H,row0,v,5);add(H,row0,m,-5)
                edges=[(y,n) for y,n in adj(x) if y in V]
                deg=Counter()
                for y,n in edges: deg[coarse(y)]+=n
                for y,n in edges:
                    Y=coarse(y); u=F(x,y); w=F(y,x)
                    add(H,row1,u,n);add(H,row0,w,n)
                    if x<y:
                        row=('gradient',name,x,y)
                        for q,c in ((u,1),(w,-1),(v,-1),(Z(y),1)): add(E,row,q,c)
                    row=('edgeavg',k,X,Y)
                    add(E,row,u,num*n/(den*deg[Y]))
                    if j==0: add(E,row,var(('baseEdge',s,underlying(Y))),-1)
                    if j==k-1 and rev(x) in V and rev(y) in V and x<rev(x):
                        row=('edgeRev',name,x,y)
                        add(E,row,u,1);add(E,row,F(rev(x),rev(y)),-1)
            if j==0:
                row=('atleast2',k);add(H,row,m,2)
                for z,n in rest.items():
                    if not n: continue
                    loss=var(('loss',k,z))
                    add(H,row,loss,-n)
                    hit=('survives',k,z);add(H,hit,m,1);add(H,hit,loss,-1)
                    for h in range(1,z+1):
                        u=Z((1,0,0,((z,h),)))
                        cap=('loss-zero',k,z,h)
                        add(H,cap,u,1);add(H,cap,loss,1);add(H,cap,m,-1)
                        add(H,hit,u,-comb(z,h))
    def matrix(rows):
        I=[];A=[];K=[];b=[]
        for i,(tag,terms) in enumerate(rows.items()):
            for v,c in terms: I.append(i);K.append(v);A.append(c)
            b.append(rhs.get(tag,0))
        return coo_matrix((A,(I,K)),shape=(len(rows),len(ids))).tocsr(),b
    A,b=matrix(E);G,h=matrix(H)
    now=monotonic()
    res=linprog([0]*len(ids),A_eq=A,b_eq=b,A_ub=G,b_ub=h,
                bounds=(0,None),method='highs',options={'time_limit':seconds})
    return res.status,len(ids),round(monotonic()-now,2)

for p in [(4,10,12,0,0),(3,12,11,0,0),(5,8,13,0,0),
          (4,11,10,1,0),(4,12,8,2,0),(4,12,9,0,1),
          (4,13,6,3,0),(4,13,7,1,1)]:
    print(p,marked(p,3),flush=True)
```
