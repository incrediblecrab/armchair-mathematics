```python
import itertools as it
import math, time
from collections import Counter, defaultdict
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, vstack, csr_matrix

# Compress the n=22 result into explicit small integer certificates. Also
# test whether coarser line prices suffice: this would exclude a larger
# family of affine images, not merely the regular tetrahedron.
start = time.monotonic()
directions = [(1,-1,0,0),(1,1,-1,-1),(3,-1,-1,-1)]

class Slice:
    def __init__(self,N):
        self.N=N
        self.T=(N+2)**2//4
        X=[(x,y-x-1,z-y-1,N+2-z) for x,y,z in it.combinations(range(N+3),3)]
        reps=sorted({tuple(sorted(x)) for x in X})
        ids={v:i for i,v in enumerate(reps)}
        oid=[ids[tuple(sorted(x))] for x in X]
        self.count=np.bincount(oid,minlength=len(reps))
        rows=[]; cols=[]; vals=[]; label=[]
        for d,w in enumerate(directions):
            lines=defaultdict(list)
            for x,o in zip(X,oid):
                k=min(a//v for a,v in zip(x,w) if v>0)
                lines[tuple(a-k*v for a,v in zip(x,w))].append(o)
            profiles=sorted({tuple(sorted(os)) for os in lines.values()})
            for os in profiles:
                for o,c in Counter(os).items():
                    rows.append(len(label));cols.append(o);vals.append(c)
                label.append(d)
        self.lab=np.array(label)
        self.A=coo_matrix((vals,(rows,cols)),shape=(len(label),len(reps))).tocsr()
        ns=len(label)
        D=coo_matrix((-np.ones(ns),(np.arange(ns),self.lab)),shape=(ns,3)).tocsr()
        self.U=vstack([hstack([self.A,D]),csr_matrix(([1.]*3,([0]*3,
                      np.arange(3)+len(reps))),shape=(1,len(reps)+3))],format='csr')
        self.b=np.r_[np.zeros(ns),1.]
        self.cache={}

    def integerize(self,x,scale):
        w=np.maximum(0,np.rint(x*scale).astype(np.int64))
        hits=self.A@w
        cap=tuple(int(max(hits[self.lab==i])) for i in range(3))
        mass=int(self.count@w)
        g=math.gcd(*cap,*w.tolist()) or 1
        return (tuple(z//g for z in cap),mass//g,tuple((w//g).tolist()))

    def get(self,q):
        if q not in self.cache:
            res=linprog(-self.count.astype(float),A_ub=self.A,
                        b_ub=np.array(q,dtype=float)[self.lab]/q[0],bounds=(0,None),
                        method='highs',options={'time_limit':5})
            self.cache[q]=res.x if res.success else None
        return self.cache[q]

    def search(self,pr,limit):
        # Checking maximal edge counts suffices because the three cut slopes
        # are nonnegative. Every strict violation lies below a tested triple.
        L=math.lcm(*(x.denominator for x in pr))
        e,m,f=[int(x*L) for x in pr]
        T=self.T
        C=np.array([((T*L-1-j*m-k*f)//e,j,k)
                    for j in range((T*L-1)//m+1)
                    for k in range((T*L-1-j*m)//f+1)],dtype=np.int64)
        left=np.arange(len(C))
        cuts=[]
        def record(x,scales):
            nonlocal left
            if x is None:return
            best=None
            for scale in scales:
                cut=self.integerize(x,scale)
                idx=left[C[left]@cut[0]>=cut[1]]
                key=(len(idx),max(cut[0]),sum(v!=0 for v in cut[2]))
                if best is None or key<best[0]:best=(key,idx,cut)
                if len(idx)==0:break
            if len(best[1])<len(left):
                left=best[1]
                cuts.append(best[2])
        P=[]
        for q in [10,17,5,7,12,24,29,39,41,60,99,1,2,3,4,6,8,9,11,13,14,15,16,18,19,20,21,22,23]:
            a,b=q*pr[1],q*pr[2]
            for i,j in [(math.floor(a),math.floor(b)),(round(a),round(b)),
                        (math.ceil(a),math.floor(b)),(math.floor(a),math.ceil(b))]:
                if not i or not j:continue
                g=math.gcd(q,i,j)
                h=(q//g,i//g,j//g)
                if h not in P:P.append(h)
        P=[(e,m,f)]+P
        deadline=time.monotonic()+limit
        for p in P:
            if not len(left) or time.monotonic()>deadline:break
            record(self.get(p),[10,20,30,50,60,100,200,600,3000,30000,10**7])
        while len(left) and time.monotonic()<deadline:
            j=left[int(np.argmax(C[left]@np.array([e,m,f])))]
            res=linprog(np.r_[-self.count.astype(float),C[j]],A_ub=self.U,b_ub=self.b,
                        bounds=(0,None),method="highs",options={'time_limit':5})
            if not res.success or res.fun>=-1e-8:break
            v=len(left)
            record(res.x[:-3],[20,60,120,600,2000,20000,10**7])
            if len(left)==v:break
        if len(left):return None,C[left[0]].tolist()
        # Delete redundant cuts; every deletion is checked on all integer triples.
        for j in reversed(range(len(cuts))):
            cand=cuts[:j]+cuts[j+1:]
            if not len(C):continue
            if cand and np.all(np.logical_or.reduce([C@q<v for q,v,_ in cand])):
                cuts=cand
        assert np.all(np.logical_or.reduce([C@q<v for q,v,_ in cuts]))
        for q,v,w in cuts:
            assert int(self.count@np.array(w))==v
            assert np.all(self.A@np.array(w)<=np.array(q)[self.lab])
        return cuts,None

near=(F(1),F(70,99),F(20,49))
coarse=(F(1),F(7,10),F(2,5))
cache={}; best=None
for n,pr in [(22,near),(22,coarse),(24,coarse),(26,coarse),(28,coarse),
             (30,coarse),(32,coarse),(36,coarse),(40,coarse),
             (18,near),(20,near),(24,near),(26,near)]:
    if time.monotonic()-start>230:break
    cert=[]
    for N in (n-2,n-1,n-3):
        if N not in cache:cache[N]=Slice(N)
        s=cache[N]
        cuts,obstacle=s.search(pr,min(22,max(1,270-(time.monotonic()-start))))
        if cuts is None:
            print("n",n,"prices",tuple(map(str,pr)),"N",N,"unexcluded triple",obstacle,flush=True)
            break
        cert.append((N,cuts))
    if len(cert)==3:
        num=sum(len(cs) for _,cs in cert)
        size=sum(sum(len(str(v))+1 for v in w) for _,cs in cert for _,_,w in cs)
        print("SUCCESS n",n,"prices",tuple(map(str,pr)),"cuts",num,"integer text bytes",size,
              "individual conditions",[(N,[(q,v) for q,v,_ in cs]) for N,cs in cert],flush=True)
        priority=(pr!=coarse,size)
        if best is None or priority<best[0]:
            best=(priority,n,pr,cert)
    if best is not None and best[0][0]==False:break
if best is not None:
    _,n,pr,cert=best
    print("EXPLICIT CERTIFICATE; site orbit order = lexicographic sorted quadruples; n",n,
          "prices",tuple(map(str,pr)),flush=True)
    for N,cs in cert:
        for q,v,w in cs:
            print("N",N,"line bounds",q,"total weight",v,"site weights",list(w),flush=True)
```
