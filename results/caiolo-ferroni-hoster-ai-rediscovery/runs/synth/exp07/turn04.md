```python
from functools import cache
from math import comb
from collections import defaultdict
from time import monotonic

clock=monotonic()
C=cache(comb)
@cache
def U(n,e):
    if e==0: return 1
    if e<0 or e>=n: return 0
    return sum(C(n-1,k-1)*(1 if k==1 else k**(k-2))*U(n-k,e-k+1)
               for k in range(1,e+2))

def unrestricted(n):
    out=defaultdict(int)
    for t in range(n+1):
        for k in range(n-t+1):
            c=C(n,t)*C(n-t,k)
            rooted=t*(t+k)**(k-1) if k else 1
            joined=t*(t-1)*2**(t-2)*(t+k)**k if t>=2 else 0
            for b in range(max(1,n-t-k)):
                v=c*U(n-t-k,b)
                if rooted:
                    out[0,t,k+b]+=v*rooted*2**t
                    if t: out[1,t,k+b]+=v*rooted
                if joined: out[0,t,k+b+1]+=v*joined
    return out

@cache
def S(n,k):
    if k<0 or n<k: return 0
    return 1 if n==0 else k*S(n-1,k)+S(n-1,k-1)

@cache
def parts(n,s):
    A=defaultdict(int)
    for k in range(1,n+1):
        for a in range(s+1):
            for b in range(s-a+1):
                v=C(s,a)*C(s-a,b)*(-1)**a*S(n-2*a-2*b,k-a-2*b)
                for i in range(b+1):
                    A[k,i]+=v*C(b,i)*(-1)**(b-i)
    return [(k,i,v) for (k,i),v in A.items() if v]

def accum(D,p,d,v):
    for i,a in enumerate(p):
        z=v*a
        D[i]+=z
        D[i+d+1]-=z

def finish(D,r,H=False):
    a=[]
    s=0
    for v in D[:r+1]:
        s+=v
        a.append(s)
    if H: assert a.pop()==-(-1)**r
    return tuple(a)

@cache
def graphic(n,s):
    if n==1: return (1,)
    D=[0]*(n+1)
    for k,i,v in parts(n,s):
        d=n-k
        if d: accum(D,graphic(k,i),d,-v*(-1)**d)
    return finish(D,n-1,True)

@cache
def bridge(n,s):
    D=[0]*(n+2)
    for k,i,v in parts(n,s):
        d=n-k+1
        accum(D,graphic(k,i),d,-v*(-1)**d)
    return finish(D,n,True)

@cache
def boolean(r):
    if not r: return (1,)
    D=[0]*(r+2)
    for k in range(r):
        d=r-k
        accum(D,boolean(k),d,-C(r,k)*(-1)**d)
    return finish(D,r)

@cache
def K(t,j):
    if t==1: return boolean(2+j)
    r=t+j+1
    D=[0]*(r+2)
    sep=[0]*r
    for h in range(t+1):
        for b in range(j+1):
            w=C(t,h)*C(j,b)
            sep[h+b]+=w<<h
            if h and (h,b)!=(t,j):
                d=t+j-h-b
                accum(D,K(h,b),d,-w*(-1)**d)
    for k,w in enumerate(sep):
        d=r-k
        accum(D,boolean(k),d,-w*(-1)**d)
    return finish(D,r)

def gamma(H):
    n=len(H)-1
    a=list(H)
    g=[]
    for i in range(n//2+1):
        v=a[i]
        g.append(v)
        for k in range(n-2*i+1):
            a[i+k]-=v*C(n-2*i,k)
    assert not any(a)
    return g

def generic_coeffs(n):
    full=unrestricted(n)
    isolated=unrestricted(n-2)
    D=C(n,2)
    r=n+2
    H=[[0]*r for j in range(n)]
    for (joined,t,j),v in full.items():
        good,rem=divmod(v*(D-j),D)
        assert not rem and j<n
        both=isolated.get((joined,t,j),0)
        h=t+j+joined
        uv=int(t==0)
        p=K(t,j) if joined else boolean(h)
        for s,w in [(uv,good-both),(uv+1,both)]:
            if w:
                q=bridge(r-h,s)
                for i,a in enumerate(p):
                    z=w*a
                    for k,b in enumerate(q):
                        H[j][i+k]+=z*b
    return [gamma(row) for row in H]

def ipoly(p,a,b):
    # b**degree * p(a/b), b a power of 2.
    shift=b.bit_length()-1
    z=p[-1]
    for k,c in enumerate(p[-2::-1],1):
        z=z*a+(c<<(k*shift))
    return z

n=73
G=generic_coeffs(n)
J=len(G)-1
d=len(G[0])-1
assert sum(g[0] for g in G)==70499420953121237002087379221284348911831100423974386192442083635724141504086559417084790201707106513195808608285450799947797622333072922
print("exact bivariate degrees (m,gamma variable)",J,d,"seconds",round(monotonic()-clock,1),flush=True)

# For m in [a,b], homogenize using m=a+(b-a)*u/(1+u).
# For [a,infinity), use m=a+u. If the transformed coefficient
# polynomials all have one strict sign at y, that sign is uniform in m.
def transform(a,b):
    T=[[0]*(d+1) for _ in range(J+1)]
    for j,g in enumerate(G):
        for k in range(j+1):
            s=C(j,k)*a**(j-k)
            for i,c in enumerate(g):
                T[k][i]+=s*c
    if b is None: return T
    R=[[0]*(d+1) for _ in range(J+1)]
    for k,p in enumerate(T):
        for j in range(k,J+1):
            s=(b-a)**k*C(J-k,j-k)
            for i,c in enumerate(p):
                R[j][i]+=s*c
    return R

def prove(a,b):
    R=transform(a,b)
    # First two sections eliminate most nonuniform samples cheaply.
    first,last=R[0],R[-1]
    middle=R[1:-1]
    for div in (8,32):
        ct=0
        sign=1
        assert all(p[0]>0 and p[-1]>0 for p in R)
        for e in range(-130,18):
            den=div*(1<<max(0,-e))
            for k in range(div,2*div):
                num=-k*(1<<max(0,e))
                if sign*ipoly(first,num,den)>=0 or sign*ipoly(last,num,den)>=0:
                    continue
                if all(sign*ipoly(p,num,den)<0 for p in middle):
                    sign=-sign
                    ct+=1
        if sign!=(-1)**d: ct+=1
        if ct==d: break
    print("m interval",a,b,"uniform disjoint negative root brackets",ct,"of",d,
          "grid",div,"seconds",round(monotonic()-clock,1),flush=True)
    return ct==d

if not prove(1,None):
    for a,b in [(1,2),(2,4),(4,8),(8,16),(16,64),(64,None)]:
        prove(a,b)
```
