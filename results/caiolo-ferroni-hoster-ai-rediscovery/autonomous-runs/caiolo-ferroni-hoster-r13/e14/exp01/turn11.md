```python
from math import comb, factorial
from fractions import Fraction
from functools import lru_cache
import numpy as np
import sympy as sp

# Rank 19 was the only rank from 18 through 24 not resolved by the
# four-pair, fixed-ground-size test. Include all prefix excess patterns.
r = 19
R = r-1
h = R//2
B = 128
mask = (1 << B)-1
assert factorial(R+4) < 1 << B
groups = [[] for _ in range(5)]

def walk(d,e,D,T):
    if len(d)==R:
        groups[e].append((d,T))
        return
    for a in range(1,6-e):
        U,V = [0]*a,[0]*a
        u=v=0
        for j in range(len(T)):
            w=factorial(a)*comb(j+a-1,a-1)
            u+=w*T[j]
            v+=w*(T[j]+((D[-1]-D[j]) << B))
            U.append(u); V.append(v)
        walk(d+(a,),e+a-1,U,V)

for a in range(1,6):
    T=[0]*a+[factorial(a)]
    walk((a,),a-1,T,T)

G=[]
for group in groups:
    ds=[d for d,_ in group]
    A=np.array([[[(v>>(B*i))&mask for i in range(h+1)] for v in T]
                for _,T in group],dtype=object)
    G.append((ds,A,A.astype(float)))
assert sum(len(ds) for ds,A,F in G)==comb(r+3,4)
del groups

def weights(e,q):
    L=R+e
    if q is None:
        return [0]*L+[1]
    return [comb(q-e+j-1,j) for j in range(L+1)]

@lru_cache(maxsize=10)
def numeric(q):
    es=range(5 if q is None else min(4,q-2)+1)
    rows=[]
    for e in es:
        w=np.array(weights(e,q),float)
        c=(w/max(w)) @ G[e][2]
        rows.append(c/c.max(axis=1)[:,None])
    return np.concatenate(rows)

def dyad(a,b):
    low=a**.65*b**.35; high=a**.35*b**.65
    d=1
    while int(low*d)+1>=high*d: d*=2
    return Fraction(int(low*d)+1,d)

def propose(C):
    def roots(j):
        y=np.roots(C[j,::-1])
        assert max(abs(y.imag))<1e-8 and max(y.real)<0
        return np.sort(-y.real)
    rr=roots(0)
    lo,hi=rr[:-1].copy(),rr[1:].copy()
    il=np.zeros(h-1,int); ih=il.copy()
    for _ in range(150):
        if any(lo>=hi):
            i=int(np.argmax(lo/hi))
            return None,(i,int(il[i]),int(ih[i]),dyad(hi[i],lo[i]))
        pts=tuple(dyad(a,b) for a,b in zip(lo,hi))
        ok=True
        for i,p in enumerate(pts,1):
            v=np.array([(-float(p))**k for k in range(h+1)])
            y=(-1)**i*np.einsum('ij,j->i',C,v)
            if min(y)<=0:
                ok=False
                j=int(np.argmin(y/np.einsum('ij,j->i',C,abs(v))))
                rr=roots(j)
                use=rr[:-1]>lo
                lo[use],il[use]=rr[:-1][use],j
                use=rr[1:]<hi
                hi[use],ih[use]=rr[1:][use],j
        if ok: return pts,None
    raise ArithmeticError("separator proposal loop")

def witness(q,bad):
    i,j,k,t=bad
    x=sp.Symbol("t")
    out=[]
    for idx in (j,k):
        for e,(ds,A,_) in enumerate(G):
            if idx<len(ds): break
            idx-=len(ds)
        c=np.array(weights(e,q),dtype=object) @ A[idx]
        P=sp.Poly.from_list([(-1)**v*int(c[v]) for v in range(h,-1,-1)],x)
        p=sp.Rational(t.numerator,t.denominator)
        assert P.eval(p)!=0
        ct=int(P.count_roots(0,p)),int(P.count_roots(0,sp.oo))
        out.append(([(j+1,a) for j,a in enumerate(ds[idx]) if a!=1],q-e,ct))
    assert out[0][-1][0]<=i and out[1][-1][0]>=i+2
    assert out[0][-1][1]==out[1][-1][1]==h
    return q,i+1,str(t),out

@lru_cache(maxsize=55)
def evalT(e,p):
    return G[e][1] @ np.array([(-p.numerator)**k*p.denominator**(h-k)
                                for k in range(h+1)],dtype=object)

def bernstein(e,a,b):
    L=R+e
    W=[[0]*(L+1) for _ in range(L+1)]
    prod=[1]
    for j in range(L+1):
        f=factorial(L)//factorial(j)
        for k,v in enumerate(prod):
            if b is None: W[j][k]=f*v
            else:
                for l in range(L-j+1):
                    W[j][k+l]+=f*v*comb(L-j,l)
        A=a-e+j
        D=1 if b is None else b-e+j
        prod=[A*x+D*y for x,y in zip(prod+[0],[0]+prod)]
    return np.array(W,dtype=object)

# If the signed T[j] change sign at most once, the binomial weights'
# monotone likelihood ratios make strict signs at both endpoints sufficient.
# For other rows, certify every coefficient after clearing the interval
# substitution. The test is exact even when the candidate points came
# solely from numerical root bounds.
def certify(a,b,pts):
    for e in range(min(4,a-2)+1):
        wa=np.array(weights(e,a),dtype=object)
        wb=np.array(weights(e,b),dtype=object)
        W=None
        for i,p in enumerate(pts,1):
            V=evalT(e,p)
            if i%2: V=-V
            if (V @ wa).min()<=0: return False
            if b==a: continue
            if (V @ wb).min()<=0: return False
            negative=V<0
            positive=V>0
            npair=np.any(np.maximum.accumulate(negative,axis=1)&positive,axis=1)
            ppair=np.any(np.maximum.accumulate(positive,axis=1)&negative,axis=1)
            use=npair & ppair
            if use.any():
                if W is None: W=bernstein(e,a,b)
                if (V[use] @ W).min()<=0: return False
    return True

def main():
    for q in (6,8,12,16,24,32,64,256,1024,10000):
        pts,bad=propose(numeric(q))
        if bad:
            print("rank 19 exact fixed-size conflict",witness(q,bad),flush=True)
            return
    bins=[]
    def cover(a,b):
        if a==b:
            C=numeric(a)
        else:
            c=2*a if b is None else (a+b)//2
            C=np.concatenate([numeric(a),numeric(c),numeric(b)])
        pts,bad=propose(C)
        if pts and certify(a,b,pts):
            bins.append((a,b,tuple(map(str,pts))))
            return
        if a==b:
            assert bad is not None
            raise ValueError(witness(a,bad))
        assert a<100000
        c=2*a-1 if b is None else min(b-1,max(a,2*a*b//(a+b)))
        cover(a,c); cover(c+1,b)
    for a in range(2,6): cover(a,a)
    cover(6,None)
    print("rank 19 all fixed ground sizes certified, prefixes",comb(r+3,4),
          "bins",[(a,b) for a,b,_ in bins],"tail separators",bins[-1][2],flush=True)

main()
```
