```python
from itertools import product
from math import gcd
from functools import reduce
from fractions import Fraction
import numpy as np

def box(r):
    return np.array([v for v in product(range(-r,r+1), repeat=3)
                     if v > (0,0,0)], dtype=np.int64)

Z, W = box(2), box(1)

def cof(A):
    return np.cross(np.roll(A,-1,axis=-2), np.roll(A,-2,axis=-2))

def lens(v, A):
    return np.abs(v @ A).sum(axis=-1)

def seeds():
    out = {}
    for m in range(3,13):
        h = 3*m//5
        col = np.array([(x,-y,m-x-y) for x in range(1,h+1)
                        for y in range(1,h+1) if 1 <= m-x-y <= h])
        for i,j,k in product(range(len(col)),repeat=3):
            if (i,j,k) != min((i,j,k),(j,k,i),(k,i,j)):
                continue
            A = np.array([col[i],np.roll(col[j],1),np.roll(col[k],2)])
            C = cof(A)
            d = abs(int(A[0] @ C[0]))
            if not (19*m**3 <= 108*d and 19*d < 4*m**3):
                continue
            if m*np.abs(C).sum(axis=1).min() < 3*d:
                continue
            if lens(Z,A).min()*lens(W,C).min() != 3*d:
                continue
            g = reduce(gcd,map(int,A.flat),m)
            A = A//g
            out[tuple(A.flat)] = A
    return list(out.values())

def directions(radius):
    T = [(x,-y,-x-y) for x in range(-radius,radius+1)
         for y in range(-radius,radius+1) if abs(x+y) <= radius]
    H = np.array(list(product(T,repeat=3)),dtype=np.int64)
    H[:,1] = np.roll(H[:,1],1,axis=1)
    H[:,2] = np.roll(H[:,2],2,axis=1)
    return H[np.gcd.reduce(np.abs(H).reshape(len(H),9),axis=1)==1]

def jet(A, H):
    C = cof(A)
    m = np.abs(A[0]).sum()
    d = int(A[0] @ C[0])
    s = 1 if d > 0 else -1
    d = abs(d)
    p0, q0 = lens(Z,A).min(), lens(W,C).min()
    z = Z[lens(Z,A)==p0]
    w = W[lens(W,C)==q0]
    f, g = z @ A, w @ C
    counts = np.zeros(7,dtype=np.int64)
    for start in range(0,len(H),2048):
        h = H[start:start+2048]
        h = h[~np.any((5*np.abs(A)==3*m) & (A*h>0),axis=(1,2))]
        if not len(h):
            continue
        c2 = cof(h)
        c1 = cof(A+h)-C-c2
        d1 = s*((h[:,0]*C[0]).sum(1)+c1[:,0]@A[0])
        d2 = s*((h[:,0]*c1[:,0]).sum(1)+c2[:,0]@A[0])
        d3 = s*(h[:,0]*c2[:,0]).sum(1)
        valid = np.ones(len(h),dtype=bool)
        if 108*d == 19*m**3:
            valid &= (d1>0) | ((d1==0)&((d2>0)|((d2==0)&(d3>=0))))
        f1 = z @ h
        p1 = np.where(f!=0,np.sign(f)*f1,np.abs(f1)).sum(2).min(1)
        g1,g2 = w@c1,w@c2
        sg = np.where(g!=0,np.sign(g),np.where(g1!=0,np.sign(g1),np.sign(g2)))
        q1s,q2s = (sg*g1).sum(2),(sg*g2).sum(2)
        q1 = q1s.min(1)
        q2 = np.where(q1s==q1[:,None],q2s,10**9).min(1)
        # Exact right-hand Taylor coefficients of P(t)Q(t)-3D(t).
        j1 = p0*q1+p1*q0-3*d1
        j2 = p0*q2+p1*q1-3*d2
        j3 = p1*q2-3*d3
        order = np.where(j1!=0,np.sign(j1),
                         np.where(j2!=0,2*np.sign(j2),3*np.sign(j3)))
        counts += np.bincount(order[valid]+3,minlength=7)
        pos = np.flatnonzero(valid & (order>0))
        if len(pos):
            ix = pos[0]
            print("positive jet", A.tolist(), h[ix].tolist(),
                  [int(v[ix]) for v in (j1,j2,j3)],flush=True)
            for e in range(1,60):
                # Use unbounded Python integers for the independent hit certificate.
                N = 2**e
                B = N*A.astype(object)+h[ix].astype(object)
                a,b,c = B.tolist()
                def cross(a,b):
                    return [a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3]
                            for i in range(3)]
                K = np.array([cross(b,c),cross(c,a),cross(a,b)],dtype=object)
                D = abs(int(B[0]@K[0]))
                mm = int(m)*N
                if not (19*mm**3<=108*D and 19*D<4*mm**3):
                    continue
                r = int(np.abs(K).max()*mm//D)
                t = int(np.abs(B).max()*np.abs(K).sum(1).min()//D)
                zz,ww = box(r),box(t)
                pp,qq = lens(zz,B),lens(ww,K)
                P,Q = int(pp.min()),int(qq.min())
                if P*Q>3*D and np.all(B*A>0) and 5*np.abs(B).max()<=3*mm:
                    print("HIT: columns",B.tolist(),"cofactor columns",K.tolist(),
                          "m,P,Q,D",mm,P,Q,D,"ratio",Fraction(P*Q,D),
                          "boxes",r,t,"argmins",zz[pp==P].tolist(),ww[qq==Q].tolist())
                    return counts,True
            raise ArithmeticError("positive jet not reconstructed")
    return counts,False

def run():
    aa = seeds()
    H = directions(3)
    print("distinct primitive equality seeds, primitive slope triples",len(aa),len(H),
          flush=True)
    total = np.zeros(7,dtype=np.int64)
    for A in aa:
        counts,hit = jet(A,H)
        if hit:
            return
        total += counts
    print("orders [-3,-2,-1,identically zero,+1,+2,+3]:", total.tolist(),flush=True)
    benchmark = np.array([[6,-3,3],[2,6,-4],[-5,1,6]])
    counts,hit = jet(benchmark,directions(6))
    print("benchmark radius 6:",counts.tolist(),"hit",hit,flush=True)

run()
```
