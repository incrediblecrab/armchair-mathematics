```python
from itertools import product
from fractions import Fraction as F
from math import lcm
from collections import deque
import numpy as np
from scipy.optimize import linprog

# Complement the unit-chord search with the k=2 long-diameter test.
# One whole row of 2x2 holes, one every p columns. Request ALL FOUR
# antipodal pairs in EVERY hole simultaneously, an upper certificate
# for any planar choice of one length-three path per hole.
class Tile:
    def __init__(self,p):
        self.p=p
        self.S=(0,1,2,4,5)  # independent masks of one three-vertex column
        self.types=[(j,h) for j in range(p) for h in (0,1) if (j,h)!=(1,1)]
        self.d=len(self.types)
        # Last features: seam top/bottom, the two corner diagonals,
        # opposite horizontal midpoints, opposite vertical midpoints.
        self.mult=[2 if h==0 else 1 for j,h in self.types]+[1,2,1,1]
        self.transitions={}
        for A,B in product(self.S,repeat=2):
            uniq={}
            for inside in product(self.S,repeat=p-1):
                m=(A,)+inside+(B,)
                if m[1]&2 or any(x&y for x,y in zip(m,m[1:])): continue
                f=[(m[j]&5).bit_count() if h==0 else int(bool(m[j]&2))
                   for j,h in self.types]
                f.extend([int(A==5),
                          int(bool(A&1 and m[2]&4))+int(bool(A&4 and m[2]&1)),
                          int(m[1]==5),int(bool(A&2 and m[2]&2))])
                uniq[tuple(f)]=m[:-1]
            self.transitions[A,B]=list(uniq.items())

    def price(self,w,r):
        # Signed maximum, with the terminal seam required to equal the
        # starting seam. Only the two endpoints of a tile survive its scan.
        step={}
        for e,alts in self.transitions.items():
            step[e]=max((sum(a*b for a,b in zip(w,f)),f,m) for f,m in alts)
        best=None
        for A in self.S:
            row={A:(0,())}
            for _ in range(r):
                row={C:max((z+step[B,C][0],walk+(B,))
                           for B,(z,walk) in row.items()) for C in self.S}
            z,walk=row[A]
            if best is None or z>best[0]: best=z,walk+(A,)
        z,walk=best
        parts=[step[b,c] for b,c in zip(walk,walk[1:])]
        feat=tuple(map(sum,zip(*(f for _,f,m in parts))))
        masks=sum((m for _,f,m in parts),())
        return z,feat,masks

    def check(self,m):
        p=self.p; W=len(m); r=W//p
        assert all(x in self.S and not(x&m[(i+1)%W]) and not(i%p==1 and x&2)
                   for i,x in enumerate(m))
        col=lambda x:m[x%W]
        obs=[sum((col(x)&5).bit_count() if h==0 else int(bool(col(x)&2))
                 for x in range(j,W,p)) for j,h in self.types]
        vals=[0]*4
        for x in range(0,W,p):
            a,b,c=map(col,(x,x+1,x+2))
            vals[0]+=int(a==5)
            vals[1]+=int(bool(a&1 and c&4))+int(bool(a&4 and c&1))
            vals[2]+=int(b==5)
            vals[3]+=int(bool(a&2 and c&2))
        return tuple(F(v,r*h) for v,h in zip(obs+vals,self.mult))

def optimize(T,r,seam=None):
    n=T.d+4
    idx=list(range(T.d)) + ([T.d] if seam is not None else [])
    target=[F(2,5)]*T.d+([seam] if seam is not None else [])
    pair=list(range(T.d+1,n))
    scale=[r*h for h in T.mult]
    cols=[(0,)*n]; sets=[(0,)*(r*T.p)]; seen=set(cols)
    q=len(idx)
    for it in range(350):
        X=np.array(cols,dtype=float)/scale
        K=len(cols)
        # Variables: independent-set probabilities, max joint inclusion z,
        # and artificial deviations used only for phase I.
        eq=np.zeros((1+q,K+1+2*q))
        eq[0,:K]=1; eq[1:,:K]=X[:,idx].T
        eq[1:,K+1:K+1+q]=np.eye(q); eq[1:,K+1+q:]=-np.eye(q)
        ub=np.zeros((3,K+1+2*q)); ub[:,:K]=X[:,pair].T; ub[:,K]=-1
        R=linprog([0]*K+[1]+[100]*(2*q),A_eq=eq,b_eq=[1]+list(map(float,target)),
                  A_ub=ub,b_ub=[0]*3,bounds=(0,None),method='highs-ds')
        assert R.success
        w=np.zeros(n)
        w[idx]=R.eqlin.marginals[1:]; w[pair]=R.ineqlin.marginals
        z,c,m=T.price(w/scale,r)
        if z+R.eqlin.marginals[0]<1.e-8 or c in seen: break
        seen.add(c); cols.append(c); sets.append(m)
    rat=lambda x:F(float(x)).limit_denominator(10**7)
    if max(R.x[K+1:])>1.e-8: return None
    mix=[(rat(x),m) for x,m in zip(R.x[:K],sets) if x>1.e-10]
    assert sum(x for x,m in mix)==1
    feat=[sum(x*y for (x,m),y in zip(mix,ys))
          for ys in zip(*(T.check(m) for x,m in mix))]
    assert [feat[j] for j in idx]==target
    hi=max(feat[j] for j in pair)
    # Certify optimality: support prices are now exact integers; the LP
    # supplied only candidate coefficients. Nonpositive joint weights
    # have absolute sum at most one.
    w=[F(0)]*n
    for j,x in zip(idx,R.eqlin.marginals[1:]): w[j]=rat(x)
    mu=[min(F(0),rat(x)) for x in R.ineqlin.marginals]
    for j,x in zip(pair,mu): w[j]=x/max(F(1),-sum(mu))
    weights=[x/h for x,h in zip(w,scale)]
    den=lcm(*(x.denominator for x in weights))
    z,c,m=T.price([int(x*den) for x in weights],r)
    lo=sum(w[j]*t for j,t in zip(idx,target))-F(z,den)
    assert lo<=hi
    return lo,hi,feat[T.d],mix

def master_og(p,r):
    W=p*r
    V={(x,y) for x in range(W) for y in range(3) if not(y==1 and x%p==1)}
    adj={u:set() for u in V}
    def edge(u,v):
        adj.setdefault(u,set()).add(v); adj.setdefault(v,set()).add(u)
    for x,y in V:
        for v in [((x+1)%W,y),(x,y+1)]:
            if v in V: edge((x,y),v)
    for t in range(r):
        rim=[((t*p+x)%W,y) for x,y in
             [(0,0),(1,0),(2,0),(2,1),(2,2),(1,2),(0,2),(0,1)]]
        for j in range(4):
            a,b=('i',t,j,0),('i',t,j,1)
            edge(rim[j],a); edge(a,b); edge(b,rim[j+4])
    best=len(adj)+1
    for s in adj:
        Q=deque([(s,0)]); dist={(s,0):0}
        while Q:
            u,i=Q.popleft(); d=dist[u,i]
            if d>=best-1: break
            for v in adj[u]:
                key=v,1-i
                if key not in dist:
                    dist[key]=d+1; Q.append(key)
                    if key==(s,1): best=min(best,d+1)
    return best

for p in (2,3,4):
    T=Tile(p)
    for r in (2,3,4,5,7,10):
        lo,hi,s,m=optimize(T,r)
        print("pitch,repeats",p,r,"all-path master odd girth",master_og(p,r),
              "exact min worst joint at vertex marginal 2/5:",str(lo),str(hi),
              "seam joint",str(s),flush=True)
    # Matching the three palettes on the vertical seam is possible iff
    # their top/bottom overlap matches: the middle is disjoint from both.
    # Compatible rings of 2 and 3 tiles give every repetition count >=2.
    for s in [F(1,5),F(1,4),F(3,10),F(7,20),F(2,5)]:
        two,three=(optimize(T,r,s) for r in (2,3))
        if two and three and max(two[1],three[1])<=F(1,5):
            print("ALL repeats >=2 certificate; pitch",p,"common seam",str(s),
                  "worst joint for 2,3 repeats",str(two[1]),str(three[1]),flush=True)
            if p==2:
                for r,ans in [(2,two),(3,three)]:
                    print("probability, column masks (symmetrize by y-reflection and p-translates)",
                          r,[(str(x),''.join(map(str,m))) for x,m in ans[3]],flush=True)
            break
    else:
        print("no common seam found on sampled grid; not an infeasibility result",p,flush=True)
```
