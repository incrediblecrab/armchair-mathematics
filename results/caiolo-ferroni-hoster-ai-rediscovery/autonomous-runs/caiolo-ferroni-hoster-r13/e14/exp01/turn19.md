```python
from math import comb, factorial, gcd
from functools import cache, reduce
from fractions import Fraction
from collections import Counter
import numpy as np

# Produce explicit separator tables for the six ranks where even flags
# in one matroid can conflict. Try one q-bin, then split only as needed.
B = 192
mask = (1 << B) - 1

@cache
def parts(n, least=1):
    if n == 0:
        return ((),)
    return tuple((a,)+p for a in range(least,n+1) for p in parts(n-a,a))

@cache
def options(f):
    out = []
    for p in parts(2+f):
        if len(p) > 1:
            c = Counter(p)
            g = reduce(gcd,c.values())
            out.append(tuple((a,v//g) for a,v in c.items()))
    return out

@cache
def factors(a,L):
    return [factorial(a)*comb(j+a-1,a-1) for j in range(L+1)]

def child(D,T,a):
    U,V = [0]*a,[0]*a
    u=v=0
    for j,w in enumerate(factors(a,len(T)-1)):
        u += w*T[j]
        v += w*(T[j]+((D[-1]-D[j]) << B))
        U.append(u); V.append(v)
    return U,V

def groups(R):
    raw = [[] for _ in range(5)]
    def walk(k,e,D,T):
        if k == R:
            raw[e].append(T)
        elif k+1 == R:
            for a in range(1,6-e):
                walk(R,e+a-1,*child(D,T,a))
        else:
            for f in range(5-e):
                both = {}
                for opt in options(f):
                    for a,_ in opt:
                        if a not in both:
                            if k:
                                U,V = child(D,T,a)
                            else:
                                U=V=[0]*a+[factorial(a)]
                            both[a] = child(U,V,2+f-a)
                    if len(opt)==1:
                        U,V=both[opt[0][0]]
                    else:
                        U,V=([sum(w*x for (_,w),x in zip(opt,col))
                              for col in zip(*(both[a][i] for a,_ in opt))]
                             for i in (0,1))
                    walk(k+2,e+f,U,V)
    walk(0,0,None,None)
    G=[]
    for e,rows in enumerate(raw):
        P=np.asarray(rows,dtype=object)
        raw[e]=None
        A=np.stack([((P>>(B*j))&mask).astype(float)
                    for j in range(R//2+1)],axis=-1)
        G.append((P,A))
    return G

def rational(a,b):
    low,high=a**.65*b**.35,a**.35*b**.65
    d=1
    while int(low*d)+1>=high*d: d*=2
    return Fraction(int(low*d)+1,d)

def propose(C):
    def roots(j):
        y=np.roots(C[j,::-1])
        if max(abs(y.imag))>1.e-8 or max(y.real)>=0: return
        return np.sort(-y.real)
    rr=roots(0)
    if rr is None: return
    lo,hi=rr[:-1].copy(),rr[1:].copy()
    for _ in range(140):
        if any(lo>=hi): return
        pp=tuple(rational(a,b) for a,b in zip(lo,hi))
        ok=True
        for i,p in enumerate(pp,1):
            v=np.array([(-float(p))**k for k in range(C.shape[1])])
            ev=(-1)**i*np.einsum("ij,j->i",C,v)
            if ev.min()<=0:
                ok=False
                rr=roots(np.argmin(ev/np.einsum("ij,j->i",C,abs(v))))
                if rr is None: return
                lo=np.maximum(lo,rr[:-1]); hi=np.minimum(hi,rr[1:])
        if ok: return pp

def sweep(r):
    R=r-1; h=R//2
    G=groups(R)
    bins=[]
    def test(a,b):
        W={}; numeric=[]
        for e,(_,A) in enumerate(G):
            L=R+e
            start=max(a,e+2)
            if b is None:
                rows=[[comb(start-e+j-1,j-k) if j>=k else 0 for j in range(L+1)]
                      for k in range(L+1)]
            elif start<=b:
                rows=[[comb(q-e+j-1,j) for j in range(L+1)] for q in range(start,b+1)]
            else: continue
            assert factorial(L)*6**4*max(map(sum,rows))<1<<B
            W[e]=np.asarray(rows,dtype=object)
            w=W[e].astype(float)
            w/=w.max(axis=1)[:,None]
            C=(w @ A).reshape(-1,h+1)
            numeric.append(C/C.max(axis=1)[:,None])
        pp=propose(np.concatenate(numeric))
        if pp is None: return False
        del numeric,C
        E=[[(-1)**i*(-p.numerator)**j*p.denominator**(h-j) for j in range(h+1)]
           for i,p in enumerate(pp,1)]
        total=0
        for e,w in W.items():
            P=G[e][0]
            for off in range(0,len(P),144):
                Y=(P[off:off+144] @ w.T).ravel()
                Z=np.stack([(Y>>(B*j))&mask for j in range(h+1)],axis=1)
                assert Z[:,0].min()>0 and Z[:,-1].min()>0
                shifts=[max(0,int(v).bit_length()-27) for v in Z.max(axis=0)]
                I=(Z>>np.array(shifts,dtype=object)).astype(np.int64)
                mat=[]; corrections=[]
                for v in E:
                    V=[x<<s for x,s in zip(v,shifts)]
                    shift=max(0,max(abs(x).bit_length() for x in V)-27)
                    M=[x>>shift for x in V]
                    mat.append(M)
                    corrections.append(sum(min(0,x) for x,s in zip(M,shifts) if s))
                # Rigorous lower bound, including both floor-rounding errors.
                # At most 12 products below 2^54, so int64 cannot overflow.
                lower=I @ np.array(mat,dtype=np.int64).T+np.array(corrections,dtype=np.int64)
                for j,k in zip(*np.nonzero(lower<=0)):
                    assert sum(x*y for x,y in zip(Z[j],E[k]))>0
                total+=len(Y)
        bins.append((a,b,','.join(map(str,pp)),total))
        return True
    def cover(a,b):
        if test(a,b): return
        assert b!=a and a<512
        k=2*a-1 if b is None else (a+b)//2
        cover(a,k); cover(k+1,b)
    if not test(2,None):
        cover(2,11); cover(12,None)
    print("r",r,"coarse types",sum(len(P) for P,_ in G),
          "certificate (first q, last q inclusive, t list, number of polynomials)",
          bins,flush=True)

for r in (18,20,21,22,23,24):
    sweep(r)
```
