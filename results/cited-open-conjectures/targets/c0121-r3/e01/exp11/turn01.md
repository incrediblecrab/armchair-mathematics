```python
import numpy as np
from collections import Counter

# Exact Newton-basis sign test on r,s >= 0, simultaneously for b,d <= 5.
B = 5
T = 4*B
K = 2*B
F = [(0,0,0,0),(0,1,0,0),(1,0,0,0),(1,0,1,0),
     (1,1,0,0),(1,1,1,0),(1,1,1,1),(1,1,2,1)]
G = [(d,b,l,k) for b,d,k,l in F]
shape = (B+1,B+1,K+1,K+1)

def mul(P, terms):
    Q = np.zeros(shape, dtype=object)
    for t in terms:
        dst = tuple(slice(h,n) for h,n in zip(t,shape))
        src = tuple(slice(0,n-h) for h,n in zip(t,shape))
        Q[dst] += P[src]
    return Q

V = np.zeros((T+1,T+1)+shape, dtype=object)
P = np.zeros(shape, dtype=object)
P[0,0,0,0] = 1
for r in range(T+1):
    Q = P
    for s in range(T-r+1):
        V[r,s] = Q
        if s < T-r:
            Q = mul(Q,G)
    if r < T:
        P = mul(P,F)

stats = Counter()
unresolved = []
examples = {}
for b in range(B+1):
    for d in range(B+1):
        H = b+d
        # Each coefficient is a nonnegative combination of bin(r,i)bin(s,j),
        # i+j <= H. Its positivity thus depends only on min(r,H),min(s,H).
        pos = V[:H+1,:H+1,b,d,:,:] > 0
        holes = (~pos & np.maximum.accumulate(pos,axis=2)
                      & np.maximum.accumulate(pos[:,:,::-1,:],axis=2)[:,:,::-1,:])
        if (b,d)==(1,1):
            holes[:,:,:,1] = False
        if holes.any():
            r,s,k,l = map(int,np.argwhere(holes)[0])
            print("INTERNAL ZERO:",(r,s,b,d,l),V[r,s,b,d,:,l].tolist())
            raise SystemExit
        top = pos[H,H]
        active = top[:-2] & top[2:]
        if (b,d)==(1,1):
            active[:,1] = False
        if not active.any():
            continue
        deg = 2*H
        C = V[:deg+1,:deg+1,b,d,:,:]
        A = C[:,:,1:-1,:]**2 - C[:,:,:-2,:]*C[:,:,2:,:]
        for r in range(deg+1):
            neg = (A[r,:deg-r+1] < 0) & active
            if neg.any():
                s,km,l = map(int,np.argwhere(neg)[0])
                k = km+1
                print("NEGATIVE DETERMINANT:",(r,s,b,d,k,l),
                      V[r,s,b,d,:,l].tolist(), A[r,s,km,l])
                raise SystemExit
        bad = np.zeros_like(active)
        for i in range(deg+1):
            row = A[0]
            for j in range(deg-i+1):
                coeff = row[0]
                new = active & ~bad & (coeff < 0)
                for km,l in np.argwhere(new):
                    if len(unresolved)<15:
                        unresolved.append((b,d,int(l),int(km)+1,i,j,coeff[km,l]))
                bad |= new
                if (b,d)==(1,2) and coeff[0,1]:
                    examples[i,j] = coeff[0,1]
                row = row[1:] - row[:-1]
            A = A[1:] - A[:-1]
        stats["nontrivial determinant polynomials"] += int(active.sum())
        stats["Newton-nonnegative"] += int((active & ~bad).sum())
        stats["mixed Newton signs"] += int(bad.sum())
print(dict(stats))
print("first unresolved (b,d,l,k,i,j,Newton coeff):", unresolved)
print("D at (b,d,l,k)=(1,2,1,1), Newton coefficients:", examples)
print("r=4,s=6,b=d=l=3, slice starting at k=0:", V[4,6,3,3,:,3].tolist())
```
