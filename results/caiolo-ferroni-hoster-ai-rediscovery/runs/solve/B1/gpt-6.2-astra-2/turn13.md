```python
from itertools import combinations
from math import comb

def affine(q,m):
    N=q**4; L=q**3*(q**3+q*q+q+1); P=q*q*(q*q+1)*(q*q+q+1)
    T=N*comb(m,2)+comb(m,3); B=m*q*q*(q*q+1); U=N*m+comb(m,2)
    return [1,N+m,L+U,q*L+2*U,P+T,q*q*P+B+3*T,
            (q*q+q)*P+q*q*B+3*T,q*(q*q+q)*P+2*q*q*B+6*T]

def beta(a):
    a=a[:]
    for j in (1,2,4):
        for i in range(8):
            if i&j:a[i]-=a[i-j]
    return a

def tensor(extra):
    n=8+extra
    out={r:[[0]*(1+(r-1)//2) for _ in range(64)] for r in range(5,9)}
    for I in combinations(range(n),4):
        for J in combinations([u for u in range(n) if u not in I],4):
            w=[0 if u in I else 1 if u in J else 2 for u in range(n)]
            for a in range(8):
                for b in range(8):
                    D=0;s=[0,0,0]
                    for i,(l,k) in enumerate(zip(w,w[1:])):
                        if l>k or (l==k and ((a,b)[l]>>s[l]&1)):D|=1<<i
                        s[l]+=1
                    for r,Z in out.items():
                        E=(1<<(r-1))-1
                        if D>E:continue
                        T=E-D
                        if T>>(r-2) or T&(2*T):continue
                        Z[8*a+b][T.bit_count()]+=1
    return out

def gamma(Z,A,B):
    return [sum(c*A[i//8]*B[i%8] for i,c in enumerate(z)) for z in zip(*Z)]

def disc(g):
    if len(g)==3:return g[1]**2-4*g[0]*g[2]
    d,c,b,a=g
    return b*b*c*c-4*a*c**3-4*d*b**3-27*d*d*a*a+18*a*b*c*d

A=affine(97,4705)
print('alpha',A,flush=True)
T=tensor(0);Z=tensor(1)
for r,z in [(8,T[8]),(7,T[7]),(7,Z[7])]:
    g=gamma(z,beta(A),beta(A))
    print(r,'gamma',g,'signs at -2^k for k=-10,...,6:',
          [1 if sum(v*(-2**(k+10))**i*1024**(3-i) for i,v in enumerate(g))>0 else -1
           for k in range(-10,7)],flush=True)

V=[]
for q in (2,3,7,23,97,1009,65537):
    for m in (0,1,(q*q+1)//2,q*q+q+1):V.append(beta(affine(q,m)))
    N=q**3+q*q+q+1; v=q*q+q+1;L=(q*q+1)*v
    V.append(beta([1,N,L,(q+1)*L,N,v*N,v*N,(q+1)*v*N]))
    n=q+5;u=comb(n,2);t=comb(n,3)
    V.append(beta([1,n,u,2*u,t,3*t,3*t,6*t]))
for i,A in enumerate(V):
    for j,B in enumerate(V[:i+1]):
        for n,Zs in enumerate((T,Z)):
            for r,z in Zs.items():
                g=gamma(z,A,B)
                if disc(g)<0:print('HIT',i,j,n,r,g,flush=True);raise SystemExit
print('no hit')
```
