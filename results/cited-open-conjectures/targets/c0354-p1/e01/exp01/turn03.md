```python
from itertools import product
from functools import cache
from math import comb
from collections import Counter

cells = list(product((-1,0,1),(0,1),(0,1),(0,1),(-1,0,1)))
def flags(u):
    x,a,j,b,y = u
    return (x >= 0 and y+j+b <= 1, x+a+j >= 1 and y <= 0)

D = [u for u in cells if flags(u) == (False,True)]
R = [u for u in cells if flags(u) == (True,False)]
def conflict(u,v):
    x,a,j,b,y = u
    X,A,J,B,Y = v
    return (x+X+a*A+j*J+b*B < 0 or
            -y-Y+(1-a)*(1-A)+(1-j)*(1-J)+(1-b)*(1-B) < 0)

coords = sorted({(u[0],u[-1]) for u in D+R})
rows = {}
for mask in range(256):
    ds = [u for i,u in enumerate(D) if mask>>i & 1]
    rs = [v for v in R if any(conflict(u,v) for u in ds)]
    count = Counter((u[0],u[-1]) for u in ds)
    count.subtract((v[0],v[-1]) for v in rs)
    rows.setdefault(tuple(count[c] for c in coords),(ds,rs))

# For p=q and r=s, A=(p+r)/(r+1)=1+u and
# Z=L(p+2r,r-1)/C(p+2r,r). The geometric bound Z<=r/(p+1)
# gives u*Z<=1. Test the entire relaxed region u,Z>=0, u*Z<=1.
halls = set()
for row in rows:
    cs = Counter()
    for g,(x,y) in zip(row,coords):
        cs[(int(x==-1)+int(y==1),int(x==1)+int(y==-1))] -= g
    halls.add(tuple(cs[k] for k in [(1,1),(1,0),(0,0),(0,1)]))
def nonnegative_quad(a,b,c):
    return min(a,c)>=0 and (b>=0 or 4*a*c>=b*b)
fails = []
for az,a,o,z in halls:
    # Slack at Z=0; u times slack at Z=1/u. For u=0, check Z slope.
    if not (min(a,a+o,az+z)>=0 and
            nonnegative_quad(a,az+a+o,az+z)):
        fails.append((az,a,o,z))
print("symmetric all p=q,r=s,d=1: relaxed Hall tests",len(halls),
      "failures",len(fails),fails[:10],flush=True)

H = 250
@cache
def data(t):
    L,C = [1],[1]
    for i in range(H):
        m,c = t+2*i,C[-1]
        L.append(4*L[-1]+(t-1)*c//(i+1))
        C.append(c*(m+1)*(m+2)//((i+1)*(m+1-i)))
    return L,C

def dot(a,b):
    return sum(c*x for c,x in zip(a,b) if c)

pars = [2,3,4,5,8,12,16,24,32,64,100,162]
hs = list(range(1,21))+[24,32,48,64,100,128,192,250]
states = Counter()
best_mixed = None
witness = None
for ip,p in enumerate(pars):
    L,C=data(p)
    for q in pars[ip:]:
        M,E=data(q)
        for h in hs:
            scores = [2*L[i]*M[h-i] for i in range(h+1)]
            B=max(scores)
            top=[i for i,x in enumerate(scores) if x==B]
            choices=(range(h) if h<=32 else
                     sorted({i+d for i in top for d in range(-4,4)} |
                            {0,h//4,h//2,3*h//4,h-1}))
            for r in choices:
                if not 0<=r<h: continue
                s=h-r-1
                X={-1:C[r]*(p+r)//(r+1),0:C[r],1:L[r]-C[r]}
                Y={-1:M[s]-E[s],0:E[s],1:E[s]*(q+s)//(s+1)}
                weights=[X[x]*Y[y] for x,y in coords]
                P,Q=scores[r:r+2]
                allgain=sum(X[u[0]]*Y[u[-1]] for u in D)-sum(X[u[0]]*Y[u[-1]] for u in R)
                assert P+allgain==Q
                g,row=max((dot(row,weights),row) for row in rows)
                opt=P+g
                assert opt>=max(P,Q)
                states[(opt>max(P,Q),(opt>B)-(opt<B))]+=1
                if opt>max(P,Q):
                    if best_mixed is None or opt*best_mixed[1]>B*best_mixed[0]:
                        best_mixed=(opt,B,(p,q,r,s),P,Q,top,rows[row])
                if opt>B:
                    witness=(p,q,r,s,P,Q,opt,B,top,rows[row])
                    break
            if witness: break
        if witness: break
    if witness: break
print("d=1 sweep: counts by (beats both input products, sign(opt-B)):",dict(states))
print("closest strictly mixed improvement:",best_mixed)
print("counterexample:",witness)
```
