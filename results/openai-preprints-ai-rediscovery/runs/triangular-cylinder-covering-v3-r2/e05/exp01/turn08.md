```python
import itertools as it
import math, time
from collections import Counter
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Test whether the metric-vertex exclusion can be made independent of the
# partition mesh. Sample the *same* shifted lattice in every assigned region;
# a projected cell union must then pay for each distinct occupied lattice line.
start = time.monotonic()
pairs = list(it.combinations(range(4), 2))
S4 = list(it.permutations(range(4)))
def perm(x,p): return tuple(x[i] for i in p)
def orient(x): return x if next(v for v in x if v)>0 else tuple(-v for v in x)
W = [orient(tuple(int(k==i)-int(k==j) for k in range(4))) for i,j in pairs]
W += [tuple(1 if k in (0,j) else -1 for k in range(4)) for j in (1,2,3)]
W += [orient(tuple(3 if k==i else -1 for k in range(4))) for i in range(4)]
tau = [sum(max(0,x) for x in w) for w in W]
Q = [tuple(-w[i]*w[j] for i,j in pairs) for w in W]
acts = {p:tuple(W.index(orient(perm(w,p))) for w in W) for p in S4}
def perm_h(h,p):
    return tuple(h[pairs.index(tuple(sorted((p[i],p[j]))))] for i,j in pairs)
def surrogate(h):
    return [F(3*t*t-sum(i*j for i,j in zip(q,h)),2*t*t) for q,t in zip(Q,tau)]
graphs = [h for h in it.product(range(2),repeat=6) if h==min(perm_h(h,p) for p in S4)]

# L_b has b cosets of the root lattice: all four residues are shifted by
# k/b together. b=2 adds the three midpoint half-steps; b=4 also adds four
# face-normal quarter-steps. Sample at spacing 1/n, with n even.
def canon(a,b):
    return min(tuple(sorted((j+k)%b for j in a)) for k in range(b))
def shift_types(b):
    ans = Counter()
    for ell,prob in [(1,F(1,6)),(2,F(2,3)),(3,F(1,6))]:
        for a in it.product(range(b),repeat=4):
            if (sum(a)+ell)%b==0:
                ans[ell,canon(a,b)] += prob/b**3
    assert sum(ans.values())==1
    return ans
def comps(N):
    for x,y,z in it.combinations(range(N+3),3):
        yield (x,y-x-1,z-y-1,N+2-z)

class Sample:
    def __init__(self,n,b,ell,a):
        M=b*n-ell
        self.b=b
        self.s = [b//math.gcd(b,*(v-w[0] for v in w)) for w in W]
        self.scale = [F(b,s*t) for s,t in zip(self.s,tau)]
        X=[]
        T=0
        for k in range(b):
            m=tuple((j+k)%b for j in a)
            N=(M-sum(m))//b
            assert b*N+sum(m)==M
            T+=((N+2)**2//4 if N>=0 else 0)
            if N>=0:
                X.extend(tuple(b*i+j for i,j in zip(v,m)) for v in comps(N))
        self.X=X
        self.T=T
        self.H=tuple(p for p in S4 if len({(i-j)%b for i,j in zip(perm(a,p),a)})==1)
        ix={x:i for i,x in enumerate(X)}
        self.act={p:np.fromiter((ix[perm(x,p)] for x in X),int,len(X)) for p in self.H}
        self.lines=[]
        for s,w in zip(self.s,W):
            d=tuple(s*j for j in w)
            pos=[i for i in range(4) if d[i]>0]
            ids={}; line=[]
            for x in X:
                k=min(x[i]//d[i] for i in pos)
                bot=tuple(i-k*j for i,j in zip(x,d))
                line.append(ids.setdefault(bot,len(ids)))
            self.lines.append(np.array(line,dtype=int))
        # Because edge steps never mix the b residue layers, the canonical
        # opposite-edge partition has exactly T lines, for every edge pairing.
        for i,j in [(0,5),(1,4),(2,3)]:
            p,q=pairs[i]
            cost=0
            for k in range(b):
                m=tuple((v+k)%b for v in a)
                N=(M-sum(m))//b
                if N<0:continue
                idx=[l for l,x in enumerate(X) if all((y-z)%b==0 for y,z in zip(x,m))]
                chosen=np.array([X[l][p]-m[p]+X[l][q]-m[q]>b*(N//2) for l in idx])
                idx=np.array(idx,dtype=int)
                cost+=len(set(self.lines[i][idx[chosen]]))+len(set(self.lines[j][idx[~chosen]]))
            assert cost==T
        self.cache={}

    def matrix(self,H):
        if H in self.cache:return self.cache[H]
        _,orb,counts=np.unique(np.minimum.reduce([self.act[p] for p in H]),
                               return_inverse=True,return_counts=True)
        rows=[];cols=[];vals=[];labels=[]
        blocks=[]
        for d in range(13):
            if d!=min(acts[p][d] for p in H):continue
            pid=self.lines[d]
            stab=[p for p in H if acts[p][d]==d]
            mins=np.minimum.reduce([pid[self.act[p]] for p in stab])
            z=np.unique(mins)
            rep=np.isin(pid,z)
            rr=np.searchsorted(z,pid[rep]); cc=orb[rep]
            enc,mults=np.unique(rr*len(counts)+cc,return_counts=True)
            rows.extend(len(labels)+enc//len(counts))
            cols.extend(enc%len(counts)); vals.extend(mults)
            labels.extend([d]*len(z))
            blocks.extend([Counter() for _ in z])
        mat=coo_matrix((vals,(rows,cols)),shape=(len(labels),len(counts))).tocsr()
        self.cache[H]=mat,counts,np.array(labels)
        return self.cache[H]

    def packing(self,h,price,limit=9):
        H=tuple(p for p in self.H if perm_h(h,p)==h)
        mat,counts,labels=self.matrix(H)
        costs=[p*c for p,c in zip(price,self.scale)]
        cap=np.array([float(c) for c in costs])[labels]
        res=linprog(-counts.astype(float),A_ub=mat,b_ub=cap,bounds=(0,None),
                    method='highs',options={'time_limit':limit})
        if not res.success:return None,None
        # Exact lower bound by rounding site-orbit weights down and globally
        # rescaling if needed; only addition of nonnegative integers in mat@w.
        L=math.lcm(*(p.denominator for p in costs))
        B=L*10**8
        w=np.maximum(0,np.floor(res.x*B).astype(np.int64))
        hits=mat@w
        assert max(hits)<2**60
        caps=np.array([int(p*B) for p in costs],dtype=np.int64)[labels]
        bad=np.flatnonzero(hits>caps)
        rho=min((F(int(caps[i]),int(hits[i])) for i in bad),default=F(1))
        raw=F(sum(int(c)*int(v) for c,v in zip(counts,w)),B)*rho
        rounded=F(math.ceil(raw*L),L)
        return rounded, self.T+res.fun

all1=(1,)*6
regular=[F(1)]*6+[F(140,99)]*3+[F(60,49)]*4
for b in (1,2,4):
    types=shift_types(b)
    print("lattice",b,"shift orbits",[(e,a,str(p)) for (e,a),p in types.items()],flush=True)
    for n in (4,6,8,10,12,16,20):
        if time.monotonic()-start>232:break
        worst=[F(0),F(0)]
        gaps=[F(0),F(0)]; fail=[0,0]; successes=[0,0]; expected=F(0)
        t0=time.monotonic()
        for (ell,a),prob in types.items():
            inst=Sample(n,b,ell,a)
            expected+=prob*inst.T
            for t,price in enumerate((surrogate(all1),regular)):
                if t and prev: # pointwise larger cost on the regular metric
                    successes[t]+=1
                    continue
                bound,delta=inst.packing(all1,price,limit=5)
                prev=bound is not None and bound>=inst.T
                if bound is None:fail[t]+=1
                else:
                    deficit=inst.T-bound
                    gaps[t]+=prob*deficit
                    worst[t]=max(worst[t],deficit)
                    successes[t]+=int(prev)
            if time.monotonic()-start>266:break
        print("n",n,"expected threshold",expected,"required",F(b*n*n,4),
              "orbits certified surrogate/regular",successes,"LP timeouts",fail,
              "expected deficits",list(map(str,gaps)),"worst deficits",list(map(str,worst)),
              "sec",round(time.monotonic()-t0,2),flush=True)
        if time.monotonic()-t0>27 or time.monotonic()-start>250:break
```
