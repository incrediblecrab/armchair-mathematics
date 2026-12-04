```python
from math import comb
from itertools import product, combinations_with_replacement
from functools import cache

D=(1,3,5)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
@cache
def K(n,k,r):
    return sum((-1)**j*C(r,j)*C(n-r,k-j) for j in range(k+1)) if 0<=r<=n else 0
def ok(x,N):
    return abs(x)<=16*N and (16*N-x)%32==0

# Recover the five profiles without assuming even level sums.
# At least ceil(16*sqrt(5))=36 is needed (35^2 < 5*256 < 36^2).
profiles=[]
for A in range(36,58):  # A^2 <= 13*256
    for B,ep in product(range(-256,257),(-1,1)):
        Q=(A,B,16*ep-A-B)
        if all(ok(sum(q*K(13,k,d) for q,d in zip(Q,D)),C(13,k)) for k in range(7)):
            profiles.append(Q)
print("shell profiles before level-sum parity:",profiles)
for Q in profiles:
    ep=sum(Q)//16
    if any(v%2 for v in Q): continue
    E=sum(d*q for d,q in zip(D,Q))//(16*ep)
    # Omit even the global singleton cost budget and the slack bounds.
    # |a|<=16, |b|<=256 follow from sum of squares <=256 and integrality.
    opts=[]
    for a,e,b in product(range(-16,17),range(2),range(-256,257)):
        c=16*ep*e-a-b
        I=(a,b,c)
        if all(ok(sum((q-x)*K(12,k,d)+u*x*K(12,k,d-1) for q,x,d in zip(Q,I,D)),C(12,k))
               for k,u in product(range(7),(-1,1))):
            opts.append((a,e,b,c))
    print("Q",Q,"E",E,"vertex types (no slack bound)",opts,flush=True)
    # Check only marked/unmarked pairs. Also check how many of the small
    # shell weights are needed for ruling out the pair.
    allowed=[]
    depth=0
    for I,J in product((x for x in opts if x[1]),(x for x in opts if not x[1])):
        x,y=(I[0],I[2],I[3]),(J[0],J[2],J[3])
        cand=[(p,8*ep*(1-h)-p) for p,h in product(range(-256,257),range(2))]
        for k in range(6):
            for u,v in product((-1,1),repeat=2):
                base=sum((z-i-j)*K(11,k,d)+(u*i+v*j)*K(11,k,d-1)
                         for z,i,j,d in zip(Q,x,y,D))
                P,R=(K(11,k,d)-(u+v)*K(11,k,d-1)+u*v*K(11,k,d-2) for d in (3,5))
                cand=[(p,r) for p,r in cand if ok(base+P*p+R*r,C(11,k))]
            if not cand: break
        depth=max(depth,k)
        if cand: allowed.append((I,J,cand))
    print("allowed mixed pairs",allowed,"last k used",depth,flush=True)
```

