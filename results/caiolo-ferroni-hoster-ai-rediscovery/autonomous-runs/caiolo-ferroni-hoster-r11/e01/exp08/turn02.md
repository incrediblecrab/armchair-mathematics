```python
from math import comb
from time import monotonic

# Expand about n=2.  For s>0 the coefficient of binom(b,s)(n-2)^s
# is independent of b; s=0 also contains the tip-deletion correction.
# A common set of alternating-sign evaluation points certifies all n and b.
K = 80
C = [[comb(i,j) for j in range(i+1)] for i in range(K+1)]
A = [[1]]
BG, DG, correction = [], [], []

def gamma(p, k):
    p = list(p)
    g = []
    for i in range(k//2+1):
        v = p[i]
        g.append(v)
        for e,w in enumerate(C[k-2*i]):
            p[i+e] -= v*w
    assert not any(p)
    return g

for j in range(K+1):
    if j:
        f = A[-1]
        A.append([(q+1)*(f[q] if q < len(f) else 0)
                  + (j-q)*(f[q-1] if q else 0) for q in range(j)])
    B, D = [0]*(j+1), [0]*(j+1)
    for i in range(j+1):
        w = C[j][i]
        sign = (-1)**(j-i)
        for q,v in enumerate(A[i]):
            B[j-i+q] += w*v
            D[q] += sign*w*v
    BG.append(gamma(B,j))
    DG.append(gamma(D,j))
    if j:
        correction.append(gamma([u+v for u,v in
                                 zip(A[j]+[0],[0]+A[j])], j))
    else:
        correction.append(None)

def components(k):
    d = k//2
    P = []
    for j in range(k+1):
        p = [0]*(d+1)
        for i,u in enumerate(BG[j]):
            for h,v in enumerate(DG[k-j]):
                p[i+h] += u*v
        P.append(p)
    Q = []
    for s in range(k):
        q = [-v for v in correction[k]] if s==0 else [0]*(d+1)
        for j in range(s,k+1):
            w = C[k-s][j-s] << (j-s)
            for i,v in enumerate(P[j]):
                q[i] += w*v
        Q.append(q)
    return Q

def sign_at(q, num, shift):
    # Sign at t=-num/2**shift, with positive denominators cleared.
    v = q[-1]
    h = shift
    for c in q[-2::-1]:
        v = (c << h)-v*num
        h += shift
    return (v>0)-(v<0)

def separators(Q, k, mesh):
    d = k//2
    if not all(q[0]>0 and q[-1]>0 for q in Q):
        return None
    check = [Q[0],Q[-1]] + Q[1:-1]
    points = []
    want = -1
    for e in range(-k-6, 2*k.bit_length()+8):
        for m in range(1<<mesh, 2<<mesh):
            shift = max(0,mesh-e)
            num = m << max(0,e-mesh)
            z = min(shift,(num & -num).bit_length()-1)
            num,shift = num >> z,shift-z
            if all(sign_at(q,num,shift)==want for q in check):
                points.append((num,1<<shift))
                want = -want
                if len(points)==d-1:
                    return points
    return None

start = monotonic()
passed, failed = [], []
for k in range(8,K+1):
    Q = components(k)
    if k==8:
        assert [u+v for u,v in zip(Q[0],Q[1])] == [
            383,101500,1688813,3864693,726215]
    for mesh in (0,2,4,6):
        cert = separators(Q,k,mesh)
        if cert is not None:
            break
    if cert is None:
        failed.append(k)
        print("No common certificate on mesh at k =",k,flush=True)
        if len(failed)>=3:
            break
    else:
        passed.append(k)
        if k==8 or k%10==0:
            print("k",k,"gamma degree",k//2,"mesh bits",mesh,
                  "separators (-numerator/denominator)",
                  cert if k<=10 else (cert[0],cert[-1]),flush=True)
    if monotonic()-start > 210:
        break
print("Certified k:",passed,"unresolved k:",failed,flush=True)
```
