```python
import itertools, math, time
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

V = [(i,j) for i in range(9) for j in range(9-i)]
idx = {p:k for k,p in enumerate(V)}
I = [p for p in V if min(*p,8-sum(p))>0]
D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nbr(p,k):
    a,b=D[k%6]
    return p[0]+a,p[1]+b
E=[]; H=[]; ei={}
for p in V:
    for k in range(3):
        q,r,t=(nbr(p,j) for j in (k,k-1,k+1))
        if all(z in idx for z in (q,r,t)):
            ei[p,q]=ei[q,p]=len(E); E.append((p,q))
            row=np.zeros(len(V),dtype=np.int64)
            for z,c in ((p,1),(q,1),(r,-1),(t,-1)): row[idx[z]]=c
            H.append(row)
H=np.array(H)
A=H[:,[idx[p] for p in I]]
B=np.zeros((42,84),dtype=np.int64)
for j,p in enumerate(I):
    for k in range(6): B[2*j:2*j+2,ei[p,nbr(p,k)]]=D[k]
assert A.shape==(84,21) and not (B@H).any()

def rat(x):
    for q in (1,2,3,4,6,12,24,60,120):
        z=np.rint(q*x)
        if np.max(abs(q*x-z),initial=0)<1e-7:
            return z.astype(np.int64),q
    f=list(map(lambda a:Fraction(float(a)).limit_denominator(10000),x))
    q=math.lcm(*(a.denominator for a in f))
    return np.array([int(a*q) for a in f],dtype=object),q

def kernel(T):
    p=1009; G=T.copy()%p; piv=[]
    for j in range(21):
        h=len(piv); nz=np.flatnonzero(G[h:,j])
        if not len(nz): continue
        i=h+int(nz[0]); G[[i,h]]=G[[h,i]]
        w=G[h]*pow(int(G[h,j]),-1,p)%p
        G=(G-G[:,j,None]*w)%p; G[h]=w; piv.append(j)
    cols=[]
    for j in sorted(set(range(21))-set(piv)):
        z=np.zeros(21,dtype=np.int64); z[j]=1; z[piv]=-G[:len(piv),j]
        for den in range(1,33):
            v=(z*den+p//2)%p-p//2
            if not (T@v).any():
                cols.append(v//math.gcd(*map(int,v))); break
        else:
            from sympy import Matrix
            cols=[]
            for w in Matrix(T.tolist()).nullspace():
                q=math.lcm(*(int(x.q) for x in w))
                cols.append(np.array([int(q*x) for x in w],dtype=np.int64))
            break
    return np.array(cols,dtype=np.int64).reshape(-1,21).T

# First resolve the nine exceptions using their exact supports from run 1.
exceptions=[
((4,103,103),'8484905ff5bbe7dd3273'),((5,60,57),'403f4befac54fee8e'),
((6,83,78),'8480912ffab77afba639'),((6,100,87),'40054b5badfdde675'),
((6,107,73),'848092affcf77f4fa649'),((8,99,119),'8482fc4bc5b727dd9277'),
((12,81,46),'80805d2dfab782fbb03a'),((23,26,97),'1579e3a7fa937c001b83'),
((26,75,67),'97fbbef4c9527ec92661')]
for t,hx in exceptions:
    S=int(hx,16); lo=np.array([S>>j&1 for j in range(84)])
    J=np.flatnonzero(lo); M=B[:,J]; U=kernel(A[lo==0])
    assert U.shape==(21,2)
    _,p,q=min((abs(int(U[p,0]*U[q,1]-U[p,1]*U[q,0])),p,q)
              for p,q in itertools.combinations(range(21),2)
              if U[p,0]*U[q,1]!=U[p,1]*U[q,0])
    (a,b),(c,d)=U[[p,q]]; det=a*d-b*c
    N=U@np.array([[d,-b],[-c,a]])
    def moves():
        out=[]
        for x,y in itertools.product(range(-5,6),repeat=2):
            if (x,y)==(0,0): continue
            v=N[:,0]*x+N[:,1]*y
            if not (v%det).any() and min(lo+A@(v//det))>=0:
                out.append((x,y))
        return out
    before=moves()
    if len(before)<3:
        for j,i in enumerate(J):
            c=np.zeros(len(J),dtype=np.int64); c[j]=1
            r=linprog(c,A_eq=M,b_eq=np.zeros(42),bounds=(1,None),method="highs")
            assert r.success
            y,q0=rat(r.eqlin.marginals)
            red=q0*c-M.T@y
            assert min(red)>=0
            lo[i]=(int(sum(red))+q0-1)//q0
    after=moves()
    print("exception",t,"height pivots",I[p],I[q],"unit moves",len(before),
          "raised bounds",[(i,int(lo[i])) for i in J if lo[i]>1],
          "certified moves",after,flush=True)

# Check more than relative-interior anchors: test integrality of the ENTIRE
# fiber, for all boundaries retaining the indicated equal-part walls.
sides=[[(i,0) for i in range(1,8)],[(8-i,i) for i in range(1,8)],
       [(0,8-i) for i in range(1,8)]]
blocked=[]
for side in sides:
    pairs=[[e for e,z in enumerate(E) if p in z] for p in side]
    assert all(len(z)==2 for z in pairs)
    blocked.append([sum(1<<e for k,z in enumerate(pairs) if not m>>k&1 for e in z)
                    for m in range(128)])
def maxsupport(t):
    walls=blocked[0][t[0]]|blocked[1][t[1]]|blocked[2][t[2]]
    J=[i for i in range(84) if not walls>>i&1]
    M=B[:,J]; k=len(J); pos=np.zeros(84,dtype=bool)
    if not M.sum(axis=1).any():
        pos[J]=True; return pos
    r=linprog(np.r_[np.zeros(k),-np.ones(k)],A_ub=np.c_[-np.eye(k),np.eye(k)],
              b_ub=np.zeros(k),A_eq=np.c_[M,np.zeros_like(M)],b_eq=np.zeros(42),
              bounds=[(0,None)]*k+[(0,1)]*k,method='highs')
    assert r.success
    x,_=rat(r.x[:k]); y,_=rat(-r.eqlin.marginals); stress=M.T@y
    assert min(x)>=0 and not (M@x).any() and min(stress)>=0
    assert np.all((x>0)!=(stress>0))
    pos[J]=x>0
    return pos

rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
def canon(t):
    u=tuple(rev[x] for x in t[::-1])
    return min(t,t[1:]+t[:1],t[2:]+t[:2],u,u[1:]+u[:1],u[2:]+u[:2])
def cost1(m):
    a=[0]+[j+1 for j in range(7) if m>>j&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(a,a[1:]))
cost=list(map(cost1,range(128))); by={}
for i,c in enumerate(cost): by.setdefault(c,[]).append(i)
def cohort(c):
    for a in range(128):
        for b in range(a,128):
            for d in by.get(c-cost[a]-cost[b],()):
                t=(a,b,d)
                if d>=a and t==canon(t): yield t

def integral_test(U):
    # For every possible nonsingular vertex basis R of projected rhombus
    # normals, evaluate U R^{-1}. Integral entries suffice because the
    # right hand sides relative to an integer anchor are all integral.
    P=A@U; d=U.shape[1]; nz=P[np.any(P,axis=1)]
    signs=np.sign(nz[np.arange(len(nz)),np.argmax(nz!=0,axis=1)])
    P=np.unique(nz*signs[:,None],axis=0)
    if d==2:
        for (a,b),(c,e) in itertools.combinations(P,2):
            det=a*e-b*c
            if det and (U@np.array([[e,-b],[-c,a]])%det).any(): return False
    elif d==3:
        # Rebase once. In re-based coordinates, integrality at every
        # invertible row basis is equivalent to unimodularity provided
        # the lattice in these coordinates is Z^3 (checked below).
        a=P[0]
        b=next(w for w in P if np.any(np.cross(a,w)))
        ab=np.cross(a,b)
        c=next(w for w in P if ab@w)
        det=ab@c
        adj=np.stack([np.cross(b,c),np.cross(c,a),ab],axis=1)
        if (U@adj%det).any(): return False
        Q=P@adj//det
        for i in range(len(Q)-2):
            v=np.cross(Q[i],Q[i+1:-1])
            if np.max(abs(v@Q.T))>1: return False
        # P is lexicographically sorted, but the last two rows could also
        # form a bad pair: any bad triple was already tested at its first row.
    else: raise ValueError(d)
    return True

start=time.monotonic()
for costval in (18,19):
    hist=Counter(); bad=[]; co=list(cohort(costval))
    for j,t in enumerate(co):
        if time.monotonic()-start>258: break
        pos=maxsupport(t); U=kernel(A[~pos]); d=U.shape[1]
        ok=integral_test(U) if d in (2,3) else None
        hist[d,str(ok)]+=1
        if ok is False and len(bad)<5: bad.append((t,d))
    print("wall cost",costval,"processed",sum(hist.values()),"of",len(co),
          "(maximum free dimension,all vertex bases integral)",sorted(hist.items()),
          "first nonintegral basis patterns",bad,"elapsed",round(time.monotonic()-start,1),
          flush=True)
```
