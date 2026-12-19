```python
from math import isqrt
from fractions import Fraction as Q
from collections import Counter

def pack(N,D,J,B,r):
    if not J: return N*N < 8*r*D
    a=N-J
    e=8*r*D*B-a*a*B-J**3*D
    return e>0 and e*e>4*a*a*J**3*D*B

old=set()
for L in range(2,45):
    for N in range(max(24,L),8*L):
        for D in range(24,N-L+4):
            t=isqrt(4*D-1)
            n=N+t+1
            r=min(L,n-D,(n-max(41,D-2))//2)
            if r<=0 or r*r<N+1: continue
            if (N+107)**2>=r*r*(N+213): continue
            if not pack(N,D,L,min(L*D,3*L+5*(N-L)),r): continue
            J=max(0,L-7)
            if not pack(N,D,J,min(J*D,3*J+5*(N-L-D+3)),r): continue
            old.add((N,D,L))
print("previous triples reproduced:",len(old))

# A spanning tree of the core containing all hub edges has >=D-b leaves
# (b is 0 or 1 at the hub), hence diameter <=N+1-(D-b).
# After appending the arms, a diameter uses at most two of them.
# Reattaching single leaves after stripping costs >9/(14 sqrt(D)) each:
# their core neighbors have degree >=2 throughout reattachment.
# Reattaching the unique long-arm tip costs >=1/2 (support degree >=2).
counts=Counter()
stages=[set() for _ in range(3)]
boxes=set()
for N,D,L in old:
    J=max(0,L-7)
    for t in range(1,isqrt(4*D-1)+1):
        for arm in (0,1):
            n=N+t+arm
            r=min(L,(n-max(41,D-2))//2,n-D,
                  (N+2-D+1+min(2,t)+arm)//2)
            if r<=0 or not pack(N,D,L,min(L*D,3*L+5*(N-L)),r): continue
            if not pack(N,D,J,min(J*D,3*J+5*(N-L-D+3)),r): continue
            stages[0].add((N,D,L))
            if (18*(t-arm))**2 >= (14*(2-arm))**2*D: continue
            stages[1].add((N,D,L))
            h=n-2*r
            # First charge box covers the entire remaining degree range.
            assert D<=48
            c=max(107,2+(Q(h)-Q(3*t,4)+Q(11,30))//Q(3,10))
            m=n+c-1
            if m*m>=r*r*(2*m-n+1): continue
            stages[2].add((N,D,L))
            boxes.add((N,D,L,t,arm,r,c))
            counts[arm]+=1
print("surviving triples after tree, leaf budget, charge + actual-order Hong:",
      [len(S) for S in stages])
print("surviving expanded boxes by arm:",dict(counts))
if boxes:
    print("ranges (N,D,L,t,arm,r,c_lower):",
          [(min(a),max(a)) for a in zip(*boxes)])
    print("first, maximal N, maximal r, maximal residual after hub BFS layer 1:",
          min(boxes),max(boxes),max(boxes,key=lambda z:z[5]),
          max(boxes,key=lambda z:z[0]-z[1]-z[5]))
```
