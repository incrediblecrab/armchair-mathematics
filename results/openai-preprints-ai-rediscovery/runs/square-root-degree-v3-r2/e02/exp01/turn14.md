```python
import math
import time
from functools import lru_cache
from fractions import Fraction
from collections import Counter, defaultdict

import numpy as np
from scipy.optimize import linprog

@lru_cache(None)
def C(m):
    return np.array([math.comb(m,j) for j in range(m+1)],dtype=np.int64)

@lru_cache(None)
def K(m):
    return np.array([[sum((-1)**i*math.comb(j,i)*math.comb(m-j,k-i)
                      for i in range(max(0,k+j-m),min(j,k)+1))
                      for k in range(6)] for j in range(m+1)],dtype=np.int64)

@lru_cache(None)
def end(m):
    return np.array([0,1,2,m-2,m-1,m])

@lru_cache(None)
def profiles(m):
    E=end(m).tolist()
    coeff=[]
    for j in range(m+1):
        a=[Fraction(int(C(m)[j]),int(C(m)[t]))*math.prod(
           Fraction(j-s,t-s) for s in E if s!=t) for t in E]
        q=math.lcm(*(x.denominator for x in a))
        coeff.append((np.array([int(x*q) for x in a]),q))
    base=np.array([(i,j) for i in range(C(m)[2]+1) for j in range(C(m)[2]+1)])
    ends=np.empty((len(base),6),dtype=np.int64)
    ends[:,0]=0
    ends[:,2:4]=base
    inner=sorted(set(range(m+1))-set(E),key=lambda j:-coeff[j][1])
    out=[]
    for last in (0,1):
        ends[:,5]=last
        for s in range(m+1):
            ends[:,1]=s
            for t in range(m+1):
                ends[:,4]=t
                v=ends
                for j in inner:
                    a,q=coeff[j]
                    b=v@a
                    v=v[(b>=0)&(b<=C(m)[j]*q)&(b%q==0)]
                    if not len(v): break
                if len(v): out.append(np.column_stack([v@a//q for a,q in coeff]))
    return np.vstack(out)

@lru_cache(None)
def bucket(m,last,t):
    v=profiles(m)
    if last:
        # Either orientation of the all-plus output is possible.
        pass
    return np.vstack((v[(v[:,-1]==last)&(v[:,-2]==t)],
        C(m)-v[(v[:,-1]==1-last)&(v[:,-2]==m-t)]))

@lru_cache(None)
def annihilate6(m):
    return np.array([sum((-1)**i*math.comb(j,i)*math.comb(m-j,6-i)
                     for i in range(max(0,6+j-m),min(j,6)+1)) for j in range(m+1)])

def negfaces(n):
    m=len(n)-1
    v=np.vstack([bucket(m-1,int(n[-1]),t) for t in (int(n[-2]),int(n[-2])-1)
                 if 0<=t<m])
    high=np.minimum(C(m-1),n[1:])
    low=np.maximum(0,n[1:]-np.r_[C(m-1)[1:],0])
    v=v[np.all((v>=low)&(v<=high),axis=1)]
    u=n[:-1]-np.column_stack((np.zeros(len(v),dtype=int),v[:,:-1]))
    ok=((C(m-1)-2*u)@annihilate6(m-1)==0)
    return u[ok],v[ok]

def win(a,b,D,d,e):
    if not b: return False
    if not e: return a==0 and b*b>d*D*D
    if (e*a)**2>=max(0,d-e)*b*b: return e*a*a+b*b>e*D*D
    gap=d*D*D-b*b-a*a*(d-e)
    return gap<0 or (2*a*b)**2*(d-e)>gap*gap

def separated(G):
    if not len(G): return True
    if np.any(G.min(0)>0) or np.any(G.max(0)<0): return True
    if np.any(np.all(G==0,axis=1)): return False
    scale=np.maximum(1,np.abs(G).max(0))
    sol=linprog(np.zeros(G.shape[1]),A_ub=G/scale,b_ub=-np.ones(len(G)),
                bounds=(None,None),method="highs")
    if sol.success:
        z=sol.x/scale
        q=np.rint(z*(10**9/max(abs(z)))).astype(np.int64)
        # Exact separation, with an explicit dot-product overflow check.
        if int(abs(q).max())*int(abs(G).max())*G.shape[1]<2**63 and max(G@q)<0:
            return True
    return False

def run(m,limit):
    start=time.monotonic()
    P=profiles(m)
    W=(C(m)-2*P)@K(m)
    D=1<<m
    counts=Counter()
    survivors=defaultdict(list)
    for d,e in [(5,4),(5,2),(5,0),(3,4),(1,4)]:
        cap=np.array([e,d,e,d,e,d])
        jj=np.arange(6)
        for i in np.flatnonzero(np.all((W==0)|(jj<=cap),axis=1)):
            if time.monotonic()-start>limit:
                print("TIME LIMIT",flush=True)
                break
            w=W[i]
            if not win(abs(int(w[0])),abs(int(w[1])),D,d,e): continue
            n=P[i]
            u,v=negfaces(n)
            wu,wv=(C(m-1)-2*u)@K(m-1),(C(m-1)-2*v)@K(m-1)
            ok=np.all(((wu+wv==0)|(jj<=cap))&
                      ((wu-wv==0)|(jj+1<=np.where(jj%2,e,d))),axis=1)
            ok &= (wu[:,0]-wv[:,0])*w[1]>=0
            u,v=u[ok],v[ok]
            js=end(m-1)
            G=m*v[:,js]-(js+1)*n[js+1]
            if separated(G): continue
            counts["one-face survivors"]+=1
            r=len(v)
            # If i and j have face types I,J, their common -- profile H
            # determines the other three profiles. Enumerate H by splitting V_I.
            local=[[] for _ in range(r)]
            J=end(m-2)
            for I in range(r):
                X,H=negfaces(v[I])
                # X corresponds to i negative and j positive.
                for Z in range(I,r):
                    # Y is j negative and i positive. A is the ++ face.
                    Y=v[Z,:-1]-np.column_stack((np.zeros(len(H),dtype=int),H[:,:-1]))
                    A=u[I,:-1]-np.column_stack((np.zeros(len(H),dtype=int),Y[:,:-1]))
                    cc=C(m-2)
                    ok=np.all((Y>=0)&(Y<=cc)&(A>=0)&(A<=cc),axis=1)
                    ids=np.flatnonzero(ok)
                    if not len(ids): continue
                    a,x,y,h=[cc-2*t[ids] for t in (A,X,Y,H)]
                    # The other two inferred profiles can have layer degree
                    # greater than five. Explicitly test every forbidden moment.
                    kmax=m-2
                    @lru_cache(None)
                    def dummy(): pass
                    if not hasattr(run,"higher"): run.higher={}
                    if m not in run.higher:
                        run.higher[m]=np.array([[sum((-1)**l*math.comb(j,l)*math.comb(m-2-j,k-l)
                             for l in range(max(0,k+j-(m-2)),min(j,k)+1))
                             for k in range(6,m-1)] for j in range(m-1)])
                    ok=np.all(a@run.higher[m]==0,axis=1)&np.all(y@run.higher[m]==0,axis=1)
                    for shift,p in [(0,a+x+y+h),(1,a-x+y-h),(1,a+x-y-h),(2,a-x-y+h)]:
                        forbid=jj+shift>np.where((jj+shift)%2,d,e)
                        ok &= np.all(p@K(m-2)[:,forbid]==0,axis=1)
                    for t in ids[ok]:
                        for I0,Z0,Y0 in [(I,Z,Y[t]),(Z,I,X[t])]:
                            vec=np.r_[(m-1)*H[t,J]-(J+1)*v[I0,J+1],
                                      (m-1)*Y0[J]-(J+1)*u[I0,J+1]]
                            local[I0].append((Z0,vec))
            # Remove impossible coordinate types to a fixed point: all m-1
            # other coordinates must supply both required child incidences.
            live=set(range(r))
            while True:
                keep={I for I in live if not separated(np.array([vec for Z,vec in local[I]
                                                                if Z in live]))}
                if keep==live: break
                live=keep
            if separated(G[sorted(live)]):
                counts["excluded by pair compatibilities"]+=1
            else:
                counts["still open"]+=1
                survivors[d,e].append((int(w[0]),int(w[1]),n.tolist(),r,len(live)))
    print("m",m,dict(counts),{k:len(v) for k,v in survivors.items()},
          "seconds",round(time.monotonic()-start,1),flush=True)
    for k,v in survivors.items(): print(k,"sample",v[:3],flush=True)

run(13,100)
run(14,145)
```
