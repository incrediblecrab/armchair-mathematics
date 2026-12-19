```python
from itertools import product, permutations
from math import comb, isqrt, prod, gcd
from collections import Counter
import numpy as np

# Test untruncated four-block encodings. Allow arbitrary relative rotation
# between the encoding and the real even-parity seed's three principal axes.
H = 1 << 46
def Fourier(ms, axes):
    n = sum(ms)
    lo = [[0]*3 for _ in ms]
    hi = [[0]*3 for _ in ms]
    opts = [[(2*j-m,comb(m,j)) for j in range(m+1)] for m in ms]
    for cell in product(*opts):
        k, mult = zip(*cell)
        if k[0] < 0: continue
        f = prod(mult)*(1+(k[0]>0))
        v = [sum(k[g]*axes[g][j] for g in range(4)) for j in range(3)]
        h = sum(t*t for t in v)
        if not h: continue
        for j,t in enumerate(v):
            l = isqrt((H*t)**2//h)
            u = l + (l*l*h!=(H*t)**2)
            if t<0: l,u=-u,-l
            for g,e in enumerate(k):
                lo[g][j] += f*min(e*l,e*u)
                hi[g][j] += f*max(e*l,e*u)
    # D enclosed in units 1/(2^n H); theta is beta_n in those units.
    return lo,hi,2*n*comb(n-1,(n-1)//2)*H

def det3(A):
    return sum(A[0][j]*(A[1][(j+1)%3]*A[2][(j+2)%3]-
                        A[1][(j+2)%3]*A[2][(j+1)%3]) for j in range(3))

def certify(lo,hi,theta):
    mid = [[(x+y)//2 for x,y in zip(l,h)] for l,h in zip(lo,hi)]
    err = [[max(y-x,z-y) for x,y,z in zip(l,m,h)] for l,m,h in zip(lo,mid,hi)]
    # For exact D and positive weights, let B=sum_g D_g D_g^t / w_g.
    # The Cauchy bound is sum(w) * tr(QB), where KyFan_2(Q)<=1.
    # sup_Q tr(QB) = max(lambda_max(B), tr(B)/2), for B>=0.
    def witness(ws):
        den=prod(ws); W=sum(ws)
        B=[[0]*3 for _ in range(3)]; C=[[0]*3 for _ in range(3)]
        for m,e,w in zip(mid,err,ws):
            f=(den//w)*W
            for j,k in product(range(3),repeat=2):
                B[j][k]+=f*m[j]*m[k]
                C[j][k]+=f*(abs(m[j])*e[k]+abs(m[k])*e[j]+e[j]*e[k])
        lim=den*theta**2
        if sum(B[j][j]+C[j][j] for j in range(3))>2*lim: return False
        slack=lim-max(map(sum,C))
        A=[[slack*(i==j)-B[i][j] for j in range(3)] for i in range(3)]
        return (all(A[j][j]>=0 for j in range(3)) and
                all(A[i][i]*A[j][j]>=A[i][j]**2 for i,j in [(0,1),(0,2),(1,2)]) and
                det3(A)>=0)
    # Floating point only proposes rational Cauchy weights; it cannot certify.
    X=np.array([[float(k/theta) for k in row] for row in mid])
    Q=.5*np.eye(3)
    for it in range(240):
        w=np.sqrt(np.maximum(1e-28,np.einsum("ij,jk,ik->i",X,Q,X)))
        ws=[max(1,int(round(2**30*v/max(w)))) for v in w]
        if witness(ws): return it
        B=(X.T/w)@X
        ev,U=np.linalg.eigh(B)
        P=np.outer(U[:,-1],U[:,-1]) if ev[-1]>np.trace(B)/2 else .5*np.eye(3)
        Q+=(2/(it+4))*(P-Q)
    return -1

shapes=[((1,0),(0,1),(-1,-1)),((2,0),(-1,2),(-1,-2)),((1,0),(0,1),(1,0)),
        ((1,0),(-1,0),(0,0)),((2,1),(-1,1),(1,-2))]
zs=[(1,1,1),(1,1,0),(1,0,0),(2,1,-1),(0,0,0)]
parts=[(m,1,1,1) for m in [1,2,3,4,7,8,15,16,31,32,63,64]]+[
    (2,2,1,1),(3,2,2,1),(3,3,3,3),(6,3,2,1),(7,6,5,4),(12,4,2,2)]
stats=Counter(); miss=[]
for ms in parts:
    for si,zi,(h,l) in product(range(5),range(5),[(1,16),(1,4),(1,1),(2,1)]):
        axes=[(0,0,l)]+[(h*x,h*y,l*z) for (x,y),z in zip(shapes[si],zs[zi])]
        lo,hi,beta=Fourier(ms,axes)
        it=certify(lo,hi,beta)
        stats[("unresolved" if it<0 else "adaptive" if it else "first tangent")]+=1
        if it<0: miss.append((ms,si,zi,h,l))
print("General four-block encodings, all channel seeds and rotations:",dict(stats))
print("Unresolved (not violations):",len(miss),miss[:24])
```
