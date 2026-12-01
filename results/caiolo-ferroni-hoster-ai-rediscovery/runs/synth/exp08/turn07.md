```python
from math import comb, log, exp, frexp
from fractions import Fraction
from functools import cache
from collections import Counter
import numpy as np
import sympy as sp

@cache
def G(q,n,j):
    if j in (0,n): return 1
    return G(q,n-1,j-1)+q**j*G(q,n-1,j)

def add(v,p,m):
    for i,c in enumerate(p): v[i]+=m*c

def gamma(p):
    d=len(p)-1; out=[]
    for i in range(d//2+1):
        out.append(p[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(out)))
    assert min(out)>=0
    return out

def circuit_tables(q,T,K):
    # E[t,n]: empty decoration. M[t,n]: upper interval from a nonvertical
    # flat of projected corank t and remaining kernel dimension n.
    M=[[None]*(K+1) for _ in range(T+1)]
    E=[[None]*(K+1) for _ in range(T+1)]
    F=[[1]]
    for n in range(1,K+1):
        v=[0]*(n+2); p=[0]*(n+1)
        for j in range(n): add(v,F[j],(-1)**(n-j+1)*G(q,n,j))
        run=0
        for i in range(n//2+1):
            run+=v[i]-v[n+1-i]; p[i]=p[n-i]=run
        F.append(p)
    for t in range(T+1):
        A=[]; W=[]
        for n in range(K+1):
            d=t+n; v=[0]*(d+1)
            for s in range(t):
                if s or n:
                    add(v,M[s][n],(-1)**(t-s+1)*(comb(t+1,t-s) if s else 1)*q**((t-s)*n))
            A.append(v)
            if d==0: M[t][n]=E[t][n]=[1]; W.append([0]); continue
            for prev,dest in [(A,E),(W,M)]:
                w=v[:]
                for h in range(n): add(w,prev[h],(-1)**(n-h)*G(q,n,h))
                p=[0]*d; run=(-1)**(d+1)
                for i in range((d+1)//2):
                    run+=w[i]-w[d-i]; p[i]=p[d-1-i]=run
                dest[t][n]=p
            a=v[:]; add(a,M[t][n],-1); W.append(a)
    return F,E

# Compare the two matched vertical evaluations independently using their
# structure: the star seed is AG(3,2) direct sum AG(3,2); the triangle
# seed is a full 1-dimensional fiber over the binary 8-circuit.
def seed_geometry(qindex):
    if qindex==0:
        def aff(i,u):
            if i==0: return (2**(4-u)*G(2,3,u-1)) if u else 1
            return G(2,4-i,u-i)
        return [(i+j,[(u*5+v,aff(i,u)*aff(j,v))
                      for u in range(i,5) for v in range(j,5) if u+v>i+j])
                for i in range(5) for j in range(5)]
    states=[(0,0)]+[(u,j) for u in range(1,8) for j in range(2)]
    return [(u+j,[(1+(v-1)*2+e,(comb(8-u,v-u) if v<7 else 1)*2**((v-u)*(1-e)))
                  for v in range(max(1,u),8) for e in range(j,2) if (u,j)!=(v,e)])
            for u,j in states]

def vertical(E,k,D):
    # Aggregate F*_[0,J] forward along strict superflat transitions.
    V=[[0]*(r+1) for r,row in D]; V[0]=[1]
    h=[0]*len(E[k])
    for i,(r,row) in enumerate(D):
        for j,c in enumerate(V[i]):
            for l,z in enumerate(E[k-r]): h[j+l]+=c*z
        for t,m in row:
            gap=D[t][0]-r; m*=(-1)**(gap+1)
            for j,c in enumerate(V[i]):
                for e in range(gap+1): V[t][j+e]+=m*c
    return h

def sturm(p):
    f=sp.Poly.from_list(p[::-1],sp.Symbol('x'),domain=sp.ZZ).primitive()[1].sqf_part()
    a,b=f,f.diff().primitive()[1]; sig=[]
    while not a.is_zero:
        l=1 if a.LC()>0 else -1
        sig.append((l*(-1)**a.degree(),int(sp.sign(a.TC())),l))
        if b.is_zero: break
        s=-1 if b.LC()>0 or (a.degree()-b.degree()+1)%2==0 else 1
        a,b=b,s*a.prem(b).primitive()[1]
    def var(i):
        s=[t[i] for t in sig if t[i]]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return f.degree(),var(0)-var(1),var(1)-var(2)

def val(p,a,b):
    v=p[-1]; e=b.bit_length()-1
    for i,c in enumerate(reversed(p[:-1]),1): v=(c<<(i*e))+a*v
    return v

def dyadic(v):
    m,e=frexp(v)
    return Fraction(round(m*(1<<24)))*(Fraction(2)**(e-24))

def uniform(q,k,E,F):
    # E,F are in the gamma basis here. At z=-a/b, bound only terms
    # adverse to the target sign, using 0 <= gamma_l(F_D) <= gamma_l(F_PG).
    p=E[k]; n=len(p)-1
    assert min(p)>0
    roots=sorted(abs(c) for c in np.roots([c/max(p) for c in p[::-1]]))
    assert len(roots)==n
    worst=0
    for i,(lo,hi) in enumerate(zip(roots,roots[1:]),1):
        ok=False; target=(-1)**i
        for f in (0.5,0.3,0.7,0.15,0.85,0.4,0.6,0.2,0.8,0.1,0.9):
            s=dyadic(exp((1-f)*log(lo)+f*log(hi))); a,b=s.numerator,s.denominator
            if not lo<s<hi: continue
            base=target*val(p,-a,b)
            if base<=0: continue
            err=0
            for j in range(1,k+1):
                u=E[k-j]; w=F[j]
                m=target*val(u,-a,b)*G(q,k,j)*b**(n+2-len(u)-len(w))
                minus=val(w,-a,b); plus=val(w,a,b)
                err+=abs(m)*((plus-minus if m>0 else plus+minus)//2)
            if err<base:
                worst=max(worst,(10**6*err+base-1)//base); ok=True; break
        if not ok: return None
    # At zero and at negative infinity the signs are forced by nonnegative
    # gamma coefficients and the strictly positive endpoint coefficients of E.
    return worst

for q in (2,3,4,5,8,16,64,256):
    F,E=circuit_tables(q,12,24)
    if q==2:
        assert E[3][0]==[3,11,3] and E[11][4][0]==12373563490883595
        for i in range(2):
            D=seed_geometry(i)
            counts=Counter()
            for t,m in D[0][1]: counts[D[t][0]]+=m
            assert counts[4]==(1010,1176)[i] and counts[6]==(252,1848)[i]
            h=vertical(E[4],8,D)
            print("C5, k=8, vertical evaluation",i,"rank 12, 1296 points",
                  "gamma",gamma(h),"Sturm(H)",sturm(h),flush=True)
    F=list(map(gamma,F))
    successful=[]; inconclusive=[]
    for t in (2,3,4,7,11,12):
        e=list(map(gamma,E[t]))
        for k in (3,4,8,12,16,24):
            result=uniform(q,k,e,F)
            if result is None: inconclusive.append((t,k))
            else: successful.append((result,t,k))
    print("q, all-decoration certificates/36, worst successful adverse ppm with (t,k), unproved:",
          q,len(successful),max(successful,default=None),inconclusive,flush=True)
```
