```python
from math import comb, factorial, lcm, prod
import numpy as np

def div(n, d):
    q, rem = divmod(n, d)
    assert rem == 0
    return q

def linear(c, h, b=0):
    # (x+h)c(x)+b, in ascending powers.
    return [v+h*w for v,w in zip([b]+c, c+[0])]

def ev(c, x):
    v = 0
    for z in reversed(c):
        v = x*v+z
    return v

def interp(values, degree):
    v = values[:degree+1]
    newton = []
    for j in range(degree+1):
        newton.append(div(v[0], factorial(j)))
        v = [b-a for a,b in zip(v,v[1:])]
    c = [newton[-1]]
    for j in reversed(range(degree)):
        c = linear(c,-j-1,newton[j])
    assert ev(c,degree+2) == values[degree+1]
    return c

def scan(r,k,s,g):
    K = [s+j+g*(j>=k) for j in range(r)]
    N = K[-1]+r-1
    R = r*(r-1)//2
    W = prod(v-w for j,v in enumerate(K) for w in K[:j])
    den = [prod(v-w for w in K if w!=v) for v in K]
    d = lcm(*den)
    idx = np.arange(r)[:,None]+np.array(K)[None,:]
    deg = [sum(K[-p:]) for p in range(1,5)]

    def sample(x):
        H = lcm(*range(x+1,x+N))
        E = [1,0,0,0,0]
        jets = [[1,0,0,0,0]]
        for m in range(N):
            if m:
                h = div(H,x+m)
                for j in range(min(m,4),0,-1):
                    E[j] += h*E[j-1]
            v = [z*(x+m+1)**j for j,z in enumerate(E)]
            jets.append([sum(comb(m-j,p-j)*(-H)**(p-j)*v[j] for j in range(p+1))
                         if p<=m else 0 for p in range(5)])
        jets = np.array(jets,dtype=object)
        Y = np.array([x+v for v in K],dtype=object)
        U = np.empty((r,r),dtype=object)
        U[0] = 1
        for i in range(1,r):
            U[i] = U[i-1]*(Y+i-1)
        c = [1]
        for y in Y:
            c = [v-(y+i)*w for i,(v,w) in enumerate(zip([0]+c,c+[0]))]
        T = []
        for y,z in zip(Y,den):
            t = [0]*(r-1)+[1]
            for i in range(r-1,0,-1):
                t[i-1] = c[i]+(i+y)*t[i]
            T.append([div(d,z)*v for v in t])
        T = np.array(T,dtype=object)
        if x==1:
            assert np.array_equal(T@U,d*np.eye(r,dtype=object))
        def pair(A,B):
            return (A*B.T).sum()
        A,B,C = [T@(U*jets[idx,p]) for p in (1,2,3)]
        AA = A@A
        L = [0,A.trace(),2*d*B.trace()-AA.trace(),
             3*d*d*C.trace()-3*d*pair(A,B)+pair(AA,A),
             4*d**3*pair(T,U*jets[idx,4])-4*d*d*pair(A,C)-2*d*d*pair(B,B)
             +4*d*pair(AA,B)-pair(AA,AA)]
        f = [1]
        tail = W
        out = []
        for p in range(1,5):
            f.append(div(sum(L[j]*f[p-j] for j in range(1,p+1)),p))
            tail *= prod(range(x,x+K[-p]))
            out.append(div(tail*f[p],(d*H)**p))
        return out

    vals = list(zip(*(sample(x) for x in range(1,deg[-1]+3))))
    layers = []
    stats = []
    for p in range(1,5):
        c = interp(vals[p-1],deg[p-1])
        for n in K[:-p]:
            for h in range(n):
                c = linear(c,h)
        assert len(c)==sum(K)+1 and c[-1]==W*comb(R,p)
        layers.append(c)
        pos = [i for i,v in enumerate(c) if v>0]
        neg = [i for i,v in enumerate(c) if v<0]
        stats.append((len(pos),len(c)-len(pos)-len(neg),len(neg),min(pos),max(pos)))
        if neg:
            u = neg[0]
            print("CANDIDATE",list(range(r)),K,(u,p,R+sum(K)-u-p),c[u],flush=True)

    # Independent holdout from (8.1), at a=t modulo t^5.
    x,t = deg[-1]+5,1000000007
    m = t**5
    P = [1]
    for n in range(1,N+1):
        z = x
        for h in range(1,n):
            z = z*(x+n-h+h*t)%m
        P.append(z)
    M = [[P[i+j] for j in K] for i in range(r)]
    det = 1
    for i in range(r):
        det = det*M[i][i]%m
        inv = pow(M[i][i],-1,m)
        for j in range(i+1,r):
            z = M[j][i]*inv%m
            for h in range(i+1,r):
                M[j][h] = (M[j][h]-z*M[i][h])%m
    v = W*prod(prod(range(x,x+n)) for n in K)
    assert (v+sum(t**p*ev(c,x) for p,c in enumerate(layers,1)))%m == det
    print("(r,k,s,g)",(r,k,s,g),"(positive,zero,negative,first+,last+) by p:",stats,flush=True)
    if s==0 and g==2*r:
        u = sum(K)-7
        print("sample",(u,4,R+sum(K)-u-4),layers[3][u],flush=True)

for k in (6,11):
    for s in (0,1):
        for g in (12,24):
            scan(12,k,s,g)
```
