```python
from math import comb, factorial
from fractions import Fraction
from functools import cache, reduce
from itertools import chain
from collections import Counter
from math import gcd
import numpy as np

# Certify all integer ground sizes after grouping refinements of the
# rank-two gaps. Floating point proposes separators; the verifier uses
# only integers, with exact fallback wherever its lower bound is loose.
B = 160
MASK = (1 << B)-1

@cache
def parts(n,lo):
    if n==0:
        return ((),)
    return tuple((j,)+p for j in range(lo,n+1) for p in parts(n-j,j))

@cache
def choices(f):
    opts=[]
    for p in parts(2+f,1):
        if len(p)<2: continue
        c=Counter(p)
        g=reduce(gcd,c.values())
        opts.append(tuple((a,v//g) for a,v in c.items()))
    return opts

@cache
def factors(a,L):
    return [factorial(a)*comb(j+a-1,a-1) for j in range(L+1)]

def child(D,T,a):
    U,V=[0]*a,[0]*a
    u=v=0
    for j,w in enumerate(factors(a,len(T)-1)):
        u+=w*T[j]
        v+=w*(T[j]+((D[-1]-D[j])<<B))
        U.append(u); V.append(v)
    return U,V

def groups(r):
    R=r-1
    assert factorial(R+4)*6**4 < 1<<B
    G=[[] for _ in range(5)]
    def walk(k,e,D,T):
        if k==R:
            G[e].append(T)
        elif k+1==R:
            for a in range(1,6-e):
                walk(R,e+a-1,*child(D,T,a))
        else:
            for f in range(5-e):
                both={}
                for opt in choices(f):
                    for a,_ in opt:
                        if a not in both:
                            if k:
                                U,V=child(D,T,a)
                            else:
                                U=V=[0]*a+[factorial(a)]
                            both[a]=child(U,V,2+f-a)
                    if len(opt)==1:
                        U,V=both[opt[0][0]]
                    else:
                        U,V=([sum(w*x for (_,w),x in zip(opt,col))
                              for col in zip(*(both[a][i] for a,_ in opt))]
                             for i in (0,1))
                    walk(k+2,e+f,U,V)
    walk(0,0,None,None)
    out=[]
    for e,g in enumerate(G):
        T=np.asarray(g,dtype=object)
        G[e]=None
        shape=(*T.shape,R//2+1)
        F=np.empty(shape)
        I=np.empty(shape,dtype=np.int64)
        shifts=np.empty(shape[1:],dtype=int)
        for i in range(shape[-1]):
            v=(T>>(B*i))&MASK
            F[:,:,i]=v
            s=np.maximum(0,np.frexp(F[:,:,i].max(axis=0))[1]-27)
            shifts[:,i]=s
            I[:,:,i]=v>>s.astype(object)
        assert I.min()>=0 and I.max()<1<<27
        out.append((T,F,I.reshape(len(T),-1),[int(s) for s in shifts.flat]))
    return out

def dyad(a,b):
    low,high=a**.65*b**.35,a**.35*b**.65
    d=1
    while int(low*d)+1>=high*d: d*=2
    return Fraction(int(low*d)+1,d)

def propose(C):
    def roots(j):
        y=np.roots(C[j,::-1])
        if max(abs(y.imag))>1.e-8 or max(y.real)>=0: return None
        return np.sort(-y.real)
    rr=roots(0)
    if rr is None: return
    lo,hi=rr[:-1].copy(),rr[1:].copy()
    for _ in range(140):
        if any(lo>=hi): return
        pp=[dyad(a,b) for a,b in zip(lo,hi)]
        ok=True
        for i,p in enumerate(pp,1):
            v=np.array([(-float(p))**k for k in range(C.shape[1])])
            y=(-1)**i*np.einsum('ij,j->i',C,v)
            if min(y)<=0:
                ok=False
                rr=roots(np.argmin(y/np.einsum('ij,j->i',C,abs(v))))
                if rr is None: return
                lo=np.maximum(lo,rr[:-1]); hi=np.minimum(hi,rr[1:])
        if ok: return tuple(pp)
    return None

def weights(L,e,a,b):
    if b is None:
        # Vandermonde: row k multiplies binom(q-a,k), q>=a.
        return [[comb(a-e+j-1,j-k) if j>=k else 0 for j in range(L+1)]
                for k in range(L+1)]
    if b-a<=32:
        return [[comb(q-e+j-1,j) for j in range(L+1)] for q in range(a,b+1)]
    # Substitute q=(a+b*u)/(1+u), clear (1+u)^L L!.
    W=[[0]*(L+1) for _ in range(L+1)]
    P=[1]
    for j in range(L+1):
        f=factorial(L)//factorial(j)
        for i,v in enumerate(P):
            for l in range(L-j+1):
                W[i+l][j]+=v*f*comb(L-j,l)
        P=[(a-e+j)*c+(b-e+j)*d for c,d in zip(P+[0],[0]+P)]
    return W

def sweep(r):
    G=groups(r); R=r-1; h=R//2
    bins=[]; slow=0
    def certify(a,b):
        nonlocal slow
        ES=range(min(4,a-2)+1)
        W={e:weights(R+e,e,a,b) for e in ES}
        cc=[]
        for e in ES:
            w=np.array(W[e],float)
            w/=w.max(axis=1)[:,None]
            C=(w@G[e][1]).reshape(-1,h+1)
            cc.append(C/C.max(axis=1)[:,None])
        pp=propose(np.concatenate(cc))
        if pp is None: return False
        del cc,C
        for e in ES:
            T,F,I,sh=G[e]
            # Degree and constant term are positive for every complete
            # profile: every prescribed ascent/descent word has positive
            # probability. For these bases, each row weights T[L] positively.
            assert all(w[-1]>0 for w in W[e]) and all(
                (int(t)&MASK)>0 and (int(t)>>(B*h))>0 for t in T[:,-1])
            for i,p in enumerate(pp,1):
                v=[(-1)**i*(-p.numerator)**j*p.denominator**(h-j) for j in range(h+1)]
                mat=[]; corrections=[]
                for w in W[e]:
                    vv=[c<<s for c,s in zip((u*x for u in w for x in v),sh)]
                    z=max(0,max(abs(c).bit_length() for c in vv)-27)
                    vv=[c>>z for c in vv]
                    mat.append(vv)
                    corrections.append(sum(min(c,0) for c,s in zip(vv,sh) if s))
                M=np.asarray(mat,dtype=np.int64)
                # T_ji=2^s*(I_ji+eps); scaled weight=2^z*(M_ji+eta),
                # 0<=eps,eta<1. The exact product divided by 2^z is
                # at least I_ji*M_ji+min(M_ji,0) (no correction if s=0).
                assert I.shape[1]*(1<<54)+(I.shape[1]<<27) < 1<<63
                bounds=I@M.T+np.array(corrections,dtype=np.int64)
                js,ks=np.nonzero(bounds<=0)
                slow+=len(js)
                for j,k in zip(js,ks):
                    val=sum(w*sum(x*((int(t)>>(B*l))&MASK) for l,x in enumerate(v))
                            for w,t in zip(W[e][k],T[j]) if w)
                    if val<=0: return False
        bins.append((a,b,tuple(map(str,pp))))
        return True
    def cover(a,b):
        if certify(a,b): return
        if a==b or a>4096:
            raise ArithmeticError(("coarse profiles not certified",r,a,b))
        c=2*a-1 if b is None else min(b-1,max(a,2*a*b//(a+b)))
        cover(a,c); cover(c+1,b)
    for a in range(2,6): cover(a,a)
    cover(6,None)
    print("r",r,"coarse types",sum(len(T) for T,_,_,_ in G),
          "all q certified; bins",[(a,b) for a,b,_ in bins],
          "tail separators",bins[-1][2],"exact fallbacks",slow,flush=True)

for r in (18,20,21,22,23,24):
    sweep(r)
```
