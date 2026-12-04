```python
from itertools import combinations
from math import gcd
import numpy as np
import sympy as sp

# Seek genuine disjoint 3-cycle updates with c=1 on a circulant having
# MORE seconds than firsts. Only the old second coefficients will be relaxed.
# At uniform relaxation M0 has zero row and column sums. The full update
# preserves both; every nonempty proper batch has a negative column sum.
def bases():
    for n in range(6, 28, 3):
        a = n//3
        U = [(i*a)%n for i in range(3)]
        for d in range(2, 5):
            for others in combinations([j for j in range(1,n) if j!=a], d-1):
                S = {a,*others}
                if gcd(n,*S)!=1 or any(n-j in S for j in S):
                    continue
                T = {(j+k)%n for j in S for k in S}-S
                if len(T)<=d:
                    continue
                R = S|T
                for b in range(1,n):
                    if b%a==0 or b in R or n-b in S:
                        continue
                    if {(b+j)%n for j in S}-R != {(b+a)%n}:
                        continue
                    V = [(u+b)%n for u in U]
                    F = np.array([[int((j-i)%n in S) for j in range(n)] for i in range(n)])
                    E = np.array([[int((j-i)%n in T) for j in range(n)] for i in range(n)])
                    reached = (F+E)>0
                    for i in range(3):
                        assert list(np.flatnonzero((F[V[i]]>0)&~reached[U[i]]))==[V[(i+1)%3]]
                        assert list(np.flatnonzero((F[:,U[i]]>0)&~reached[:,V[i]]))==[U[i-1]]
                    yield n,sorted(S),sorted(T),U,V,F,E

def run():
    tested = 0
    for n,S,T,U,V,F,E in bases():
        tested += 1
        M0 = F.astype(float)-E*len(S)/len(T)
        J = []
        for mask in range(1,8):
            D = np.zeros_like(F)
            for i in range(3):
                h = (mask>>i)&1
                D[U[i],V[i]] = h
                D[U[i],V[(i+1)%3]] = -max(h,(mask>>((i+1)%3))&1)
            J.append(D)
        if any(np.linalg.matrix_rank(M0+D)!=n for D in J[:6]):
            continue
        if any(np.linalg.matrix_rank(A)!=n-1 for A in [M0,M0+J[-1]]):
            continue
        M0 = sp.Matrix(F)-sp.Rational(len(S),len(T))*sp.Matrix(E)
        Ds = [sp.Matrix(D) for D in J]
        one = sp.ones(n,1)
        proper = []
        for D in Ds[:6]:
            N = M0+D
            r = one.T*N
            assert max(r)<=0 and min(r)<0
            t = one.T*N.inv()
            q = sp.Rational(1,2)/(1+max(abs(v) for v in t))
            y = one.T-q*t
            assert min(y)>0 and max(y*N)<0
            proper.append(y)
        for i in range(n):
            j,k = [(i+t)%n for t in T[:2]]
            Q = sp.zeros(n)
            Q[i,j],Q[i,k] = 1,-1
            base = M0+sp.Rational(1,1000)*Q
            if any(max(y*(base+D))>=0 for y,D in zip(proper,Ds[:6])):
                continue
            def nullrow(A):
                L=A.T.nullspace()
                if len(L)!=1 or L[0][0]==0: return None
                return L[0].T/L[0][0]
            y0,y1 = nullrow(base),nullrow(base+Ds[-1])
            if y0 is None or y1 is None or min(y0)<=0 or min(y1)<=0 or y0==y1:
                continue
            # Find a row-sum perturbation g separating the two left nullvectors.
            ratios=[y0[h]/y1[h] for h in range(n)]
            p=max(range(n),key=ratios.__getitem__)
            l=min(range(n),key=ratios.__getitem__)
            t=(y0[p]/y0[l]+y1[p]/y1[l])/2
            G=sp.zeros(n)
            G[p,(p+T[0])%n]=1
            G[l,(l+T[0])%n]=-t
            assert (y0*G*one)[0]>0>(y1*G*one)[0]
            for power in (4,7,10):
                tau=sp.Rational(1,10**power)
                A=base+tau*G
                if any(not (-1<A[z,w]<0) for z in range(n) for w in range(n) if E[z,w]):
                    continue
                if any(max(y*(A+D))>=0 for y,D in zip(proper,Ds[:6])):
                    continue
                B=A.inv()
                Z=(A+Ds[-1]).inv()
                if min(B)<=0 or max(Z)>=0: continue
                print("EXACT relaxed all-batch obstruction; not a graph counterexample")
                print("n,S,T,U,V:",n,S,T,U,V)
                print("M = F - (|S|/|T|)E + (e_ij-e_ik)/1000 + tau*(e_ph - t*e_lw)")
                print("i,j,k,p,h,l,w,t,tau:",i,j,k,p,(p+T[0])%n,l,(l+T[0])%n,t,tau)
                print("proper dets at uniform base:",[(M0+D).det() for D in Ds[:6]])
                print("min B > 0:",min(B),"max full inverse < 0:",max(Z))
                print("proper dual worst column margins:",[max(y*(A+D)) for y,D in zip(proper,Ds[:6])])
                print("bases tried:",tested)
                return
    print("none found; bases tried:",tested)
run()
```
