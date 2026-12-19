```python
from itertools import permutations
from collections import deque
from functools import reduce
from operator import or_, and_
def sat(x):return 15 if x.bit_count()>=3 else x
S=[(u,r,a,b) for u in range(4) for r in range(4) for a in range(16) if a>>r&1 and sat(a)==a for b in range(16) if b>>u&1 and sat(b)==b]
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
def mask(js):return sum(1<<j for j in js)
D=tuple(mask(j for j,(v,t,c,d) in enumerate(S) if u==v and r==t and not(c&~a or d&~b)) for u,r,a,b in S)
def meet(T,U):return tuple(x&y for x,y in zip(T,U))
def card(T):return sum(x.bit_count() for x in T)
def diag(T):return sum(x>>i&1 for i,x in enumerate(T))
P=[]
for p in permutations(range(4)):
    m=[sum(1<<p[j] for j in range(4) if x>>j&1) for x in range(16)]
    P.append([ix[p[u],p[r],m[a],m[b]] for u,r,a,b in S])
rep=[i for i in range(n) if min(p[i] for p in P)==i]
def key(T):return tuple(T[i] for i in rep)
def leq(a,b):return all(not(x&~y) for x,y in zip(a,b))
top=((1<<n)-1,)*n
M={(c,k):top for c in range(1,7) for k in range(6)}
M[1,0]=pre(C,D)
while True:
    Q=dict(M)
    for (c,k),T in M.items():
        for dest,H in [((min(c+1,6),k),C),((c,min(k+1,5)),R)]:
            Q[dest]=meet(Q[dest],pre(H,T))
    if Q==M:break
    M=Q
print("unassisted coarse strip common (size, diagonal):")
for c in range(1,7): print(c,[(card(M[c,k]),diag(M[c,k])) for k in range(6)])
# Exact minimal tables for unassisted sequences; test diagonal at legitimate winding.
A={};queue=deque()
def add(T,c,k,word):
    B=A.setdefault((c,k),{})
    z=key(T)
    if any(leq(y,z) for y in B):return
    for y in [y for y in B if leq(z,y)]:del B[y]
    B[z]=(T,word);queue.append((z,c,k))
add(pre(C,D),1,0,"C")
while queue:
    z,c,k=queue.popleft()
    if z not in A[c,k]:continue
    T,v=A[c,k][z]
    add(pre(C,T),min(c+1,3),k,"C"+v)
    add(pre(R,T),c,min(k+1,4),"R"+v)
for c in range(1,4):
    print("down-closed exact strip minima",c,[(len(A[c,k]),min(diag(T) for T,v in A[c,k].values())) for k in range(5)])
print("representative bad plain cyclic strip words",[v for T,v in A[3,4].values() if not diag(T)][:10])
```

