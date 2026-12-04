```python
from math import comb, gcd, lcm
from fractions import Fraction
from collections import Counter
import numpy as np

# Biased Parseval gives a separate exact constraint at every rational h/q.
# D_S g is the mixed 0/1 difference, averaged on the other inputs at h/q.
# Its degree is <=d-|S| with integer Newton coefficients, so
# Z_S = q^(d-|S|) E[D_S g] is integral. For N=q^d, t=N E[g]:
#   t(N-t) = sum_{S nonempty} (h(q-h))^|S| Z_S^2 .
# The sum of Z_S on level k is the z^k coefficient computed below.
# Use the exact minimum integer square sum with that sum and binom(n,k)
# entries, not only the l1 lower bound. No symmetry of g is assumed.

d=5
def ch(n,k):
    return comb(n,k) if 0<=k<=n else 0
U=np.array([comb(d,i) for i in range(d+1)],dtype=np.int64)
D=lcm(*map(int,U))

def jet(q,h):
    return np.array([[sum(comb(i,r)*comb(d-i,k-r)*(-1)**(k-r)*
                          h**(i-r)*(q-h)**(d-i-k+r)
                          for r in range(max(0,k+i-d),min(i,k)+1))
                      for i in range(d+1)] for k in range(d+1)],dtype=np.int64)
W=jet(2,1)
T=np.array([[sum(3**(d-i-j+2*r)*comb(i,r)*comb(d-i,j-r)
                 for r in range(max(0,j+i-d),min(i,j)+1))
             for i in range(d+1)] for j in range(d+1)],dtype=np.int64)

def capmat(n):
    return np.array([[ch(j,i)*ch(n-j,d-i)*(D//int(U[i]))
                      for i in range(d+1)] for j in range(n+1)],dtype=np.int64)
caps={n:capmat(n) for n in range(d,81)}
choose_table=np.array([[ch(n,k) for k in range(1,d+1)] for n in range(81)])
def sqmin(s,cnt):
    a=np.abs(s)//cnt
    return (2*a+1)*np.abs(s)-a*(a+1)*cnt

# Regenerate only profiles violating the degree-5 Bernstein box; the
# complementary indicator accounts for upper violations.
cand=[]; ar=[]
for t in range(1,32):
    L=t*(32-t); lim=10*(t+L)//32
    p,q,r=np.meshgrid(np.arange(26),np.arange(26),np.arange(-lim,lim+1),indexing='ij')
    p,q,r=p.ravel(),q.ravel(),r.ravel()
    for e in [0,1]:
        for h in [0,1]:
            a=5*e+(1-2*e)*p; b=5*h+(1-2*h)*q
            C=np.column_stack([np.full_like(p,e),a,r,t-e-h-a-b-r,b,np.full_like(p,h)])
            V=np.abs(C@W[1:].T)
            keep=(V.sum(axis=1)<=L)&((C@T.T).min(axis=1)<0)
            C,V=C[keep],V[keep]
            nmax=np.maximum(d,2*(d*L-V@np.arange(d-1,-1,-1))//32)
            for n in np.unique(nmax):
                A=C[nmax==n]; H=A@caps[n].T
                A=A[((H>=0)&(H<=D*comb(int(n),d))).all(axis=1)]
                if len(A): cand.append(A); ar.extend([int(n)]*len(A))
C=np.vstack(cand); n=np.array(ar)
print("starting profiles",len(C))
for q in range(2,32):
    old=len(C)
    for h in range(1,q):
        if gcd(h,q)>1: continue
        J=C@jet(q,h).T
        L=J[:,0]*(q**d-J[:,0])
        base=h*(q-h)
        energy=sqmin(J[:,1:],choose_table[n]) * np.array([base**k for k in range(1,d+1)])
        keep=(L>=energy.sum(axis=1))
        # A nonzero g, or 1-g, remains nonzero on every fixing of
        # coordinates outside some highest-degree monomial. Conditional
        # acceptance and rejection each have mass >=min(h,q-h)^d / q^d.
        keep &= (np.minimum(J[:,0],q**d-J[:,0])>=min(h,q-h)**d)
        # Uniform total influence bound can be strengthened by the refined
        # level energies; iterate to a fixed upper bound on the active arity.
        if q==2:
            while True:
                upper=np.maximum(d,2*(d*L-energy@np.arange(d-1,-1,-1))//32)
                if (upper>=n).all(): break
                n=np.minimum(n,upper)
                energy=sqmin(J[:,1:],choose_table[n])
            keep &= (L>=energy.sum(axis=1))
        C,n=C[keep],n[keep]
    if len(C)!=old or q==31: print("denominators through",q,"surviving",len(C))
H=C@T.T
for m in range(5,9):
    bad=H.min(axis=1)<0
    print("elevated m",m,"violators",int(bad.sum()))
    if bad.any():
        i,j=min(((i,j) for i in np.flatnonzero(bad) for j in range(m+1) if H[i,j]<0),
                key=lambda ij:Fraction(int(H[ij]),comb(m,ij[1])))
        print("worst",Fraction(int(H[i,j]),4**d*comb(m,j)),
              "j",j,"profile",C[i].tolist(),"arity cap",int(n[i]))
    H=np.pad(H,((0,0),(1,0)))+np.pad(H,((0,0),(0,1)))
```
