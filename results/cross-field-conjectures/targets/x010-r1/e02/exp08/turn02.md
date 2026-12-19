```python
import itertools, math, time
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F

# Extension entries are in units of e=1/12, in order H-left,H-right,D-left,D-right.
# Enumerate the complete contact dictionary; never discard an opposite-vertex
# root based on the orientation of its leaf. For a same-rail hub the only
# additional possible root is the rail tangency.
def data(n, ext):
    k,b,r=(n*n-3)/(4*n),(n*n+1)/(4*n),(n*n+3)/2
    T=5*(n*n+1)/(n*n+9)
    a,h,d,z=[x/12 for x in ext]
    I=[(-1-a,3+h),(1-d,5+z)]
    w=[b,-5*b]
    G=[]
    for t,(l,R) in enumerate(I):
        A=(-1)**t*(n*n-3)/12
        C=(1 if t==0 else 5)*(n*n+3)/12
        g=[l,R,0,-w[t]/k,-C/A]
        for v in I[1-t]:
            B=C-A*v-1
            D=B*B+4*A*C*v
            if D>=0:
                q=-(B+math.copysign(math.sqrt(D),B))/2
                if q:
                    g.extend([q/A,-C*v/q])
                else:
                    g.append(-B/(2*A))
        G.append([])
        for u in sorted(g):
            if l-1e-12<=u<=R+1e-12 and (not G[-1] or u-G[-1][-1]>1e-10):
                G[-1].append(u)
    return G,T

def system(n,ext):
    G,T=data(n,ext)
    U=np.array(G[0]+G[1])
    h=len(G[0]); N=len(U)
    C=np.r_[(n*n+3+(n*n-3)*U[:h])/12,
            (5*(n*n+3)-(n*n-3)*U[h:])/12]
    pairs=list(itertools.product(range(h),range(h,N)))
    adj=[(i,i+1) for i in range(N-1) if i+1!=h]
    M=np.zeros((2*N+4,N+len(pairs)+len(adj)))
    rhs=np.zeros(2*N+4)
    for i in range(N):
        M[i,i]=-C[i]
        M[N+i,i]=-U[i]
        M[2*N+(i>=h),i]=1
    M[-2,:N]=U**2
    M[-1,:N]=U
    rhs[-4:]=[5/6,1/6,T,0]
    for j,(a,b) in enumerate(pairs,N):
        M[[a,b],j]=1
        M[[N+a,N+b],j]=[U[a]-U[b],U[b]-U[a]]
    # These variables measure horizontal force, not conductance. Any
    # nonadjacent same-rail cable transmits the same force across every gap.
    for j,(a,b) in enumerate(adj,N+len(pairs)):
        M[[N+a,N+b],j]=[-1,1]
    return M,rhs,G

def check(n,ext):
    M,rhs,G=system(n,ext)
    res=linprog(np.zeros(M.shape[1]),A_eq=M,b_eq=rhs,method="highs")
    return res.status

rng=np.random.default_rng(20261204)
def samples():
    # Tight one-sided extensions, wildly unbalanced ones, and the change
    # of branch at n^2=12. The lower-left endpoint stays strictly positive.
    levels=[F(1,16),F(1,4),F(1),F(4),F(10)]
    for n in [F(49,20),F(5,2),F(3),F(45,13),F(7,2),F(5),F(8),F(12)]:
        for ext in itertools.product(levels,repeat=4):
            yield n,ext
    L=[F(1,64),F(1,8),F(1),F(2),F(5),F(11),F(18),F(48),F(120)]
    for _ in range(6000):
        n=F(int(rng.integers(40,401)),16)
        ext=tuple(L[rng.integers(6 if i==2 else len(L))] for i in range(4))
        yield n,ext

bad=[]; unknown=0; cnt=0
start=time.monotonic()
for n,ext in samples():
    cnt+=1
    st=check(float(n),list(map(float,ext)))
    if st==2:
        bad.append((str(n),tuple(map(str,ext))))
        print("candidate",bad[-1],data(float(n),list(map(float,ext)))[0],flush=True)
        if len(bad)==8: break
    elif st!=0:
        unknown+=1
    if time.monotonic()-start>235: break
print("searched",cnt,"infeasible flags",len(bad),"other statuses",unknown)
```
