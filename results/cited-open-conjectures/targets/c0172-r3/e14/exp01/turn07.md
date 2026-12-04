```python
from itertools import product, permutations
from collections import deque
from functools import reduce, lru_cache
from operator import or_
def sat(x):return 15 if x.bit_count()>=3 else x
S=[(u,r,a,b) for u,r in product(range(4),repeat=2) for a in range(16) if a>>r&1 and sat(a)==a for b in range(16) if b>>u&1 and sat(b)==b]
ix={s:i for i,s in enumerate(S)}
n=len(S)
def step(s,core):
    u,r,a,b=s
    if not core:
        for x,y,c,d in step((r,u,b,a),True):yield y,x,d,c
    else:
        for t in range(4):
            if sat(a|1<<t)==15:yield t,r,1<<u|1<<r,sat(b|1<<t)
C,R=[[[ix[t] for t in step(s,core)] for s in S] for core in (True,False)]
def pre(H,T):return tuple(reduce(or_,(T[j] for j in js),0) for js in H)
D=tuple(sum(1<<j for j,(v,t,c,d) in enumerate(S) if u==v and r==t and not(c&~a or d&~b)) for u,r,a,b in S)
P=[]
for p in permutations(range(4)):
    m=[sum(1<<p[j] for j in range(4) if x>>j&1) for x in range(16)]
    P.append([ix[p[u],p[r],m[a],m[b]] for u,r,a,b in S])
rep=[i for i in range(n) if min(p[i] for p in P)==i]
owner={}
for i in rep:
    for pi,p in enumerate(P): owner[p[i]]=i,pi
@lru_cache(maxsize=16384)
def image(row,pi):
    z=0;p=P[pi]
    while row:
        h=row&-row;z|=1<<p[h.bit_length()-1];row-=h
    return z
def lift(rr):return tuple(image(rr[i],j) for i,j in map(owner.get,range(n)))
A=[[ix[u,r,sat(a|1<<h),b] for u,r,a,b in S] for h in range(4)]
COL=[sum(1<<i for i,s in enumerate(S) if s[0]==h) for h in range(4)]
@lru_cache(maxsize=65536)
def gift(row,h):
    z=0
    while row:
        t=row&-row;z|=D[A[h][t.bit_length()-1]];row-=t
    return z
def realchord(T):
    rr={}
    for i in rep:
        z=reduce(or_,(T[A[h][i]]&COL[h] for h in range(4)),0)
        rr[i]=gift(z,S[i][0])
    return lift(rr)
def key(T):return tuple(T[i] for i in rep)
def leq(a,b):return all(not(x&~y) for x,y in zip(a,b))
def insert(d,T,w):
    a=key(T)
    if any(leq(b,a) for b in d):return False
    for b in [b for b in d if leq(a,b)]:del d[b]
    d[a]=(T,w);return True
M={(c,k):{} for c in range(1,4) for k in range(5)}
T=pre(C,D)
insert(M[1,0],T,'C')
Q=deque([(1,0,key(T))])
while Q:
    c,k,b=Q.popleft()
    if b not in M[c,k]: continue
    T,w=M[c,k][b]
    for nc,nk,H,h in [(min(c+1,3),k,C,'C'),(c,min(4,k+1),R,'R')]:
        V=pre(H,T)
        if insert(M[nc,nk],V,h+w):Q.append((nc,nk,key(V)))
L=[next(iter(M[1,k].values()))[0] for k in range(5)]
def bases(chord):
    B=[{} for _ in range(5)]
    for (c,k),Z in M.items():
        for T,w in Z.values():
            insert(B[k],realchord(T) if chord and c>1 else T,w)
    return B
for chord in (False,True):
    B=bases(chord)
    print("base with actual closing chord" if chord else "bare path base",
          [len(z) for z in B],flush=True)
    trans=[tuple(sum(1<<i for i,r in enumerate(T) if r>>j&1) for j in range(n)) for T in L]
    roots=[(sum((T[i]&trans[l][i]).bit_count() for i in range(n)),k,l,w)
           for k,Z in enumerate(B) for T,w in Z.values() for l in range(5) if k+l>=4]
    print("root checks/minimum/zero",len(roots),min(roots),sum(z==0 for z,*_ in roots))

# Local two-hub base case: arc lengths 2,2 and three arbitrary leaf tables
# on the traversed edges s--p--v--q; root is q--s; x serves q,s,p
# and y serves p,v,q. Shared vertices p,q; no pq edge. Color both hubs
# freely, check y at q and x at q using their actual neighborhoods.
def evalleaf(i,j,k):
    U,V,W=L[i],L[j],L[k]
    @lru_cache(None)
    def select(Tno,row,bonus):
        H=(U,V,W)[Tno];z=0
        while row:
            t=row&-row;z|=H[A[bonus][t.bit_length()-1]];row-=t
        return z
    rr={}
    for st in rep:
        s=S[st][0];z=0
        for x,y in product(range(4),repeat=2):
            for q in range(4):
                t0=A[q][A[x][st]]
                for p in range(4):
                    if len({s,p,q,y})<3:continue
                    r1=U[t0]&COL[p]
                    r2=select(1,gift(r1,x),y)
                    ok=sum((COL[v] for v in range(4) if len({p,v,q,x})>=3),0)
                    r3=select(2,r2&ok,y)&COL[q]
                    z|=gift(gift(gift(r3,x),y),s)
        rr[st]=z
    return key(lift(rr))
B=bases(False); H=bases(True)
from time import monotonic
start=monotonic()
counts=[0,0];tested=0;bad=[]
for i,j,k in product(range(5),repeat=3):
    T=evalleaf(i,j,k);p=min(4,i+j+k);tested+=1
    flags=[any(leq(t,T) for t in b[p]) for b in (B,H)]
    for z,ok in enumerate(flags): counts[z]+=ok
    if not all(flags):bad.append((i,j,k,flags))
    if monotonic()-start>140:break
print("two-hub quadrilateral leaf checks",tested,"contains plain/real-chord base",counts,"first misses",bad[:8])
```
