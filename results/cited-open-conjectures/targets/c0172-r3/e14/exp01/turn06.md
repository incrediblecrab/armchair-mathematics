```python
from itertools import product, permutations
from functools import reduce, lru_cache
from operator import or_, and_
def sat(m): return 15 if m.bit_count()>=3 else m
S=[(u,r,a,b) for u,r in product(range(4),repeat=2)
   for a in range(16) if sat(a)==a and a>>r&1
   for b in range(16) if sat(b)==b and b>>u&1]
ix={s:i for i,s in enumerate(S)}
n=len(S)
def mask(js):return sum(1<<j for j in js)
def step(s,core):
    u,r,a,b=s
    if not core:
        for x,y,c,d in step((r,u,b,a),True):yield y,x,d,c
    else:
        for t in range(4):
            if sat(a|1<<t)==15:yield t,r,1<<u|1<<r,sat(b|1<<t)
C,R=[[[ix[t] for t in step(s,core)] for s in S] for core in (True,False)]
def pre(H,T):return tuple(reduce(or_,(T[j] for j in js),0) for js in H)
D=tuple(mask(j for j,(v,t,c,d) in enumerate(S) if u==v and r==t and not(c&~a or d&~b)) for u,r,a,b in S)
def meet(T,U):return tuple(x&y for x,y in zip(T,U))
def card(T):return sum(x.bit_count() for x in T)
def diag(T):return sum(x>>i&1 for i,x in enumerate(T))
P=[]
for p in permutations(range(4)):
    m=[sum(1<<p[j] for j in range(4) if x>>j&1) for x in range(16)]
    P.append([ix[p[u],p[r],m[a],m[b]] for u,r,a,b in S])
rep=[i for i in range(n) if min(p[i] for p in P)==i]
owner={}
for i in rep:
    for pi,p in enumerate(P):owner[p[i]]=(i,pi)
@lru_cache(maxsize=65536)
def image(row,pi):
    p=P[pi];v=0
    while row:
        z=row&-row;v|=1<<p[z.bit_length()-1];row-=z
    return v
def lift(rr):return tuple(image(rr[i],j) for i,j in map(owner.get,range(n)))
A=[[ix[u,r,sat(a|1<<h),b] for u,r,a,b in S] for h in range(4)]
colors=[mask(i for i,s in enumerate(S) if s[0]==h) for h in range(4)]
@lru_cache(maxsize=65536)
def push(row,h):
    v=0
    while row:
        z=row&-row;v|=D[A[h][z.bit_length()-1]];row-=z
    return v
def triangle(T,U):
    @lru_cache(None)
    def mul(row):
        t=0
        while row:
            z=row&-row;t|=U[z.bit_length()-1];row-=z
        return t
    rr={}
    for i in rep:
        u=S[i][0]
        row=reduce(or_,(mul(T[A[v][i]])&colors[v] for v in range(4)),0)
        rr[i]=push(row,u)
    return lift(rr)
def closing(T,U):
    total=0
    for i,row in enumerate(T):
        while row:
            z=row&-row;total+=U[z.bit_length()-1]>>i&1;row-=z
    return total
K=4
F=[]
T=pre(C,D)
while T not in F:
    F.append(T);T=pre(R,T)
print("leaf tables up to first repeat",len(F),"repeat index",F.index(T),flush=True)
leaf=F[:K]+[reduce(meet,F[min(K,F.index(T)):] if F.index(T)<K else F[K:])]
assert len(leaf)==5
print("leaf guarantee sizes",list(map(card,leaf)),flush=True)
M=leaf.copy()
for it in range(30):
    Q=M.copy()
    for i,j in product(range(K+1),repeat=2):
        k=min(K,i+j)
        Q[k]=meet(Q[k],triangle(M[i],M[j]))
    print("ordinary closure round",it+1,"sizes",list(map(card,Q)),flush=True)
    if Q==M:break
    M=Q
else:raise RuntimeError("no fixed point")
# Use a true root triangle, not a 2-cycle made out of two leaves.
root=[]
for i,j in product(range(K+1),repeat=2):
    H=triangle(M[i],M[j])
    for l in range(K+1):
        if i+j+l>=4:root.append((closing(H,leaf[l]),(i,j,l)))
print("ordinary root common checks",len(root),"positive",sum(z>0 for z,k in root),
      "minimum",min(root),"first unresolved",[k for z,k in root if not z][:12])
```
