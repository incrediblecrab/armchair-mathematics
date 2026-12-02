```python
from collections import defaultdict
from functools import cache
from itertools import permutations
import sympy as sp

# Compute the fixed kernel K=hHL-rH. A key (i,j,d) represents
# x1^i x2^j x3^(-i-j) z^d.
def prod(A,B):
    C=defaultdict(int)
    for (i,j,d),a in A.items():
        for (u,v,e),b in B.items():
            C[i+u,j+v,d+e]+=a*b
    return {k:v for k,v in C.items() if v}

def sub(A,B):
    C=defaultdict(int,A)
    for k,v in B.items():
        C[k]-=v
    return {k:v for k,v in C.items() if v}

def ct(A):
    return {k:v for k,v in A.items() if k[:2]==(0,0)}

unit={(0,0,0):1}
roots=set(permutations((1,0,-1)))
L={(i,j,0):1 for i,j,_ in roots}
H=unit
for i,j,_ in roots:
    for d in (0,1):
        H=prod(H,{(0,0,0):1,(i,j,d):-1})
HL=prod(H,L)
h,r=ct(H),ct(HL)
K=sub(prod(h,HL),prod(r,H))
D=ct(prod(K,L))
assert not ct(K)
assert all(K.get((i,j,12-d),0)==v for (i,j,d),v in K.items())

z=sp.symbols('z')
P=lambda a: sp.Poly(a,z,domain=sp.ZZ)
den=P(sum(v*z**d for (_,_,d),v in D.items()))
theta=P(sum(v*z**(d+i*i+i*j+j*j) for (i,j,d),v in K.items()))
poch=lambda n: P(sp.prod(1-z**i for i in range(1,n+1)))
# Finite identity needed for a uniform upper-edge certificate.
lhs=theta*P((1-z**4)*(1-z)**2)
rhs=P(z)*den*poch(6)*poch(3)
print("fixed kernel identity:", lhs==rhs, "degrees(theta,D):",
      theta.degree(),den.degree(),flush=True)
assert lhs==rhs
print("sum of constant kernel coefficients on the six roots:",
      sum(K.get((i,j,0),0) for i,j,_ in roots),flush=True)

orbits=defaultdict(lambda:[0]*13)
for (i,j,d),c in K.items():
    orbits[tuple(sorted((-i,-j,i+j),reverse=True))][d]+=c
denvec=[int(den.nth(i)) for i in range(13)]

def edge(s):
    # Work in Z[z]/(z^(s+4)), using reciprocity of each Gaussian.
    cap=s+3
    one=[1]+[0]*cap

    def times(a,b):
        c=[0]*(cap+1)
        for j,y in enumerate(b):
            if y:
                for i in range(min(len(a),cap+1-j)):
                    c[i+j]+=y*a[i]
        return c

    @cache
    def gauss(n,j):
        assert 0<=j<=n
        j=min(j,n-j)
        a=one[:]
        for i in range(1,j+1):
            d=n-j+i
            for m in range(cap,d-1,-1):
                a[m]-=a[m-d]
            for m in range(i,cap+1):
                a[m]+=a[m-i]
        return a

    revN=[0]*(cap+1)
    for (w,u,v),kernel in orbits.items():
        norm=(u*u+v*v+w*w)//2
        for p in range(s-max(w,-v)+1):
            shift=norm+p*(p+w)
            if shift>cap:
                break
            a=times(gauss(s,p+w),gauss(s,p))
            a=times(a,gauss(2*s-w-2*p,s+u-p))
            a=times(a,kernel)
            for i in range(cap+1-shift):
                revN[i+shift]+=a[i]

    assert revN[:2]==[0,denvec[0]]
    def qint(a,n):
        out=[0]*len(a)
        running=0
        for i,b in enumerate(a):
            running+=b-(a[i-n] if i>=n else 0)
            out[i]=running
        return out

    revA=revN[1:]
    for i,row in enumerate((3,)*(s-1)+(2,1),1):
        for j in range(1,row+1):
            revA=qint(revA,2*(row-j)+(s+2-j)-i+1)
    for i in range(len(revA)):
        n=revA[i]-sum(denvec[j]*revA[i-j] for j in range(1,min(12,i)+1))
        revA[i],rem=divmod(n,denvec[0])
        assert rem==0

    fac=[1]+[0]*(len(revA)-1)
    for i in range(1,3*s+1):
        fac=qint(fac,i)
    diff=[a-b for a,b in zip(revA,fac)]
    first=next((i for i,v in enumerate(diff) if v),None)
    print("s, first departure from [3s]!, differences at offsets s..s+2:",
          s,first,diff[s:s+3],flush=True)
    assert first==s and diff[s]==-1
    gauss.cache_clear()

for s in (1,2,3,5,8,12,24,48,72,100):
    edge(s)
```
