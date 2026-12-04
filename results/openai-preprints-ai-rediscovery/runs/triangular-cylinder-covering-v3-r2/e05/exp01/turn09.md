```python
import itertools as it
import math, time
from fractions import Fraction as F
from collections import Counter

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, vstack, csr_matrix

# For a single shifted lattice, optimize site weights AND the prices assigned
# to the three types of projected lines. Separate each potentially bad integer
# count triple, rather than rounding just the cost at the physical prices.
start = time.monotonic()
pairs = list(it.combinations(range(4),2))
S4 = list(it.permutations(range(4)))
def orient(w): return w if next(x for x in w if x)>0 else tuple(-x for x in w)
def perm(w,p): return tuple(w[i] for i in p)
W = [orient(tuple(int(k==i)-int(k==j) for k in range(4))) for i,j in pairs]
W += [tuple(1 if k in (0,j) else -1 for k in range(4)) for j in (1,2,3)]
W += [orient(tuple(3 if k==i else -1 for k in range(4))) for i in range(4)]
tau = [sum(max(x,0) for x in w) for w in W]
act = {p:[W.index(orient(perm(w,p))) for w in W] for p in S4}
def shifts(b):
    ans = Counter()
    for ell,pr in [(1,F(1,6)),(2,F(2,3)),(3,F(1,6))]:
        for a in it.product(range(b),repeat=4):
            if (sum(a)+ell)%b: continue
            name=min(tuple(sorted((v+k)%b for v in a)) for k in range(b))
            ans[ell,name]+=pr/b**3
    return ans
def comps(N):
    for x,y,z in it.combinations(range(N+3),3):
        yield (x,y-x-1,z-y-1,N+2-z)

class Sample:
    def __init__(self,n,b,ell,a):
        X=[]; T=0
        for k in range(b):
            m=tuple((j+k)%b for j in a)
            N=(b*n-ell-sum(m))//b
            assert b*N+sum(m)==b*n-ell
            if N<0: continue
            T+=(N+2)**2//4
            X.extend(tuple(b*i+j for i,j in zip(v,m)) for v in comps(N))
        self.T=T
        H=[p for p in S4 if len({(i-j)%b for i,j in zip(perm(a,p),a)})==1]
        ix={x:i for i,x in enumerate(X)}
        orbit=np.array([min(ix[perm(x,p)] for p in H) for x in X])
        reps,oid,counts=np.unique(orbit,return_inverse=True,return_counts=True)
        self.counts=counts
        self.reps=[X[i] for i in reps]
        rows=[];cols=[];vals=[];labels=[]
        self.scale=[None]*3
        for i,w in enumerate(W):
            if min(act[p][i] for p in H)!=i: continue
            s=b//math.gcd(b,*(v-w[0] for v in w))
            d=tuple(s*j for j in w)
            cat=0 if i<6 else 1 if i<9 else 2
            c=F(b,s*tau[i])
            if self.scale[cat] is not None:assert self.scale[cat]==c
            self.scale[cat]=c
            pos=[j for j in range(4) if d[j]>0]
            stab=[p for p in H if act[p][i]==i]
            def bottom(x):
                k=min(x[j]//d[j] for j in pos)
                return tuple(v-k*h for v,h in zip(x,d))
            hits={}
            for j,x in enumerate(X):
                v=bottom(x)
                hits.setdefault(v,[]).append(j)
            for v,js in hits.items():
                if min(bottom(perm(v,p)) for p in stab)!=v:continue
                occ=Counter(int(oid[j]) for j in js)
                rows.extend([len(labels)]*len(occ)); cols.extend(occ); vals.extend(occ.values())
                labels.append(cat)
        self.A=coo_matrix((vals,(rows,cols)),shape=(len(labels),len(counts))).tocsr()
        self.lab=np.array(labels)
        C=coo_matrix((-np.ones(len(labels)),(np.arange(len(labels)),self.lab)),
                     shape=(len(labels),3)).tocsr()
        self.U=hstack([self.A,C],format='csr')
        self.U=vstack([self.U,csr_matrix(([1.,1.,1.],([0]*3,np.arange(3)+len(counts))),
                                          shape=(1,self.U.shape[1]))],format='csr')
        self.ub=np.r_[np.zeros(len(labels)),1.]
    def certify(self,trial,prices):
        # q is an integer price per line, and A*w <= q[label] is checked
        # even when the floating optimizer returned a slightly infeasible w.
        B=10**8
        w=np.maximum(0,np.rint(trial*B).astype(np.int64))
        hits=self.A@w
        q=np.array([int(hits[self.lab==i].max()) for i in range(3)],dtype=np.int64)
        total=sum(int(a)*int(v) for a,v in zip(self.counts,w))
        assert np.all(hits<=q[self.lab])
        return q,total
    def fixed(self,price):
        cap=np.array(list(map(float,price)))[self.lab]
        r=linprog(-self.counts.astype(float),A_ub=self.A,b_ub=cap,bounds=(0,None),
                  method="highs",options={"time_limit":5})
        if not r.success:return None
        return self.certify(r.x,price)
    def separate(self,triple):
        r=linprog(np.r_[-self.counts.astype(float),triple],A_ub=self.U,b_ub=self.ub,
                  bounds=(0,None),method="highs",options={"time_limit":7})
        if not r.success or r.fun>=-2e-8:return None
        return self.certify(r.x[:-3],r.x[-3:])
    def search(self,pr,verbose=False):
        cap=[a*b for a,b in zip(pr,self.scale)]
        assert cap[0]==1
        L=math.lcm(*(x.denominator for x in cap))
        q0=np.array([int(L*x) for x in cap],dtype=np.int64)
        T=self.T
        cand=[]
        for m in range((L*T-1)//q0[1]+1):
            top=L*T-q0[1]*m-1
            for f in range(top//q0[2]+1):
                e=(top-q0[2]*f)//L
                cand.append((e,m,f))
        cand=np.array(cand,dtype=np.int64)
        orig=len(cand); cuts=0
        def add(cut):
            nonlocal cuts,cand
            if cut is not None:
                q,total=cut
                # Dimension-three dot products are far inside int64 here.
                assert int(q.max())*int(cand.max())*3<2**62
                keep=cand@q>=total
                if not keep.all():cuts+=1
                cand=cand[keep]
        add(self.fixed(cap))
        for den in (1,2,3,4,5,7,10,12,17,20,29):
            if not len(cand):break
            lo=[F(math.floor(x*den),den) for x in cap]
            if 0 not in lo:add(self.fixed(lo))
        bad=[]
        while len(cand) and len(bad)<6 and cuts<80 and time.monotonic()-start<270:
            # Try first the residual triple nearest the supporting plane.
            costs=cand@q0
            j=int(np.argmax(costs))
            triple=cand[j].copy()
            cut=self.separate(triple)
            if cut is None or triple@cut[0]>=cut[1]:
                bad.append(tuple(map(int,triple)))
                cand=np.delete(cand,j,axis=0)
            else:add(cut)
        if verbose or not len(cand) and not bad:
            print("  shift target",T,"candidate triples",orig,"exact separating cuts",cuts,
                  "not excluded",bad,"unexamined",len(cand),flush=True)
        return not len(cand) and not bad,bad

physical=[F(1),F(140,99),F(60,49)]
surrogate=[F(1),F(5,4),F(7,6)]
for b in (1,2,4):
    found=False
    for n in (6,8,10,12,14,16,18,20,22,24,28,32):
        if time.monotonic()-start>235:break
        types=shifts(b)
        wins=[0,0]; targets=F(0); fail=[]
        for (ell,a),prob in types.items():
            inst=Sample(n,b,ell,a)
            targets+=prob*inst.T
            ok,bad=inst.search(physical)
            if ok:
                wins[1]+=1
                s,_=inst.search(surrogate)
                wins[0]+=int(s)
            else:fail.append((ell,a,inst.T,bad[:2]))
            if time.monotonic()-start>265:break
        print("lattice",b,"n",n,"expected target",targets,"surrogate/physical successes",
              wins,"of",len(types),"physical obstacles",fail,flush=True)
        if wins[1]==len(types):
            print("EXACT 13-AXIS REGULAR EXCLUSION, ANY MEASURABLE ASSIGNMENT:",
                  "n",n,"b",b,"threshold expectation",targets,flush=True)
            assert targets==F(b*n*n,4)
            found=True
            break
    if found:break
```
