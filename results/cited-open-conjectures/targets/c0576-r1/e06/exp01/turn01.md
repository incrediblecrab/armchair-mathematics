```python
from pathlib import Path
import tempfile
work = Path(tempfile.mkdtemp(prefix="vamos_h6_"))
src = r'''
from itertools import combinations, permutations, product
from math import comb
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint, linprog
from scipy.sparse import coo_matrix

E = 255
els = lambda s: [i for i in range(8) if s >> i & 1]
subs = lambda s,t: (s & t) == s
name = lambda s: ''.join(str(i+1) for i in els(s))
P = [1<<i for i in range(8)]
L = [sum(x) for x in combinations(P,2)]
pairs = [P[i]+P[i+4] for i in range(4)]
X = pairs[0]|pairs[2]
Q = [i|j for i,j in combinations(pairs,2) if i|j != X]
H = sorted(Q+[sum(t) for t in combinations(P,3) if not any(subs(sum(t),q) for q in Q)])
pencil = {l:[h for h in H if subs(l,h)] for l in L}
inside = {h:[l for l in L if subs(l,h)] for h in H}
aut = []
for pi in permutations(range(4)):
    if {pi[0],pi[2]} != {0,2}: continue
    for flip in product(range(2),repeat=4):
        perm = [pi[i%4]+4*(i//4 ^ flip[i%4]) for i in range(8)]
        aut.append([sum(1<<perm[j] for j in els(s)) for s in range(256)])
def reps(items,group):
    items=set(items)
    while items:
        t=min(items)
        yield t
        items.difference_update(g[t] for g in group)
def shards():
    for B in reps(L,aut):
        stab=[g for g in aut if g[B]==B]
        for u in (6,5):
            # For u=6 all pencil planes already have height 6.
            for T in ([None] if u==6 else reps(H,stab)):
                yield B,u,T
def add(*terms):
    out={}
    for d in terms:
        for i,v in d.items(): out[i]=out.get(i,0)+v
    return {i:v for i,v in out.items() if v}
def mul(a,d): return {i:a*v for i,v in d.items() if a*v}
class Model:
    def __init__(self,B,u,T=None,maxh=6):
        self.B,self.u,self.T=B,u,T
        self.lb=[];self.ub=[];self.integral=[];self.rows=[]
        def var(lo,hi,integral=False):
            i=len(self.lb);self.lb.append(lo);self.ub.append(hi);self.integral.append(int(integral));return i
        def row(d,lo=-np.inf,hi=np.inf): self.rows.append((d,lo,hi))
        self.row=row
        def onehot(domain):
            d={j:var(1 if len(domain)==1 else 0,1,True) for j in domain}
            row({i:1 for i in d.values()},1,1)
            return d
        self.y={};self.z={};self.dv={}
        for l in L:
            cap=min(3,maxh-u) if any(subs(l,h) for h in pencil[B]) else 3
            # A disjoint coplanar line consumes separate mass on [empty,H].
            # A line meeting B consumes separate mass on [p,H] at the shared point.
            self.y[l]=onehot([u] if l==B else range(cap+1))
        for h in H:
            low=u if subs(B,h) else 0
            self.z[h]=onehot([maxh] if h==T else range(low,maxh+1))
        b={l:{i:j for j,i in d.items() if j} for l,d in self.y.items()}
        c={h:{i:j for j,i in d.items() if j} for h,d in self.z.items()}
        self.b,self.c=b,c
        self.V={};self.P={}
        for h,d in self.z.items():
            for j,i in d.items(): self.V[i]=-j**3;self.P[i]=-comb(j,3)
        for l,d in self.y.items():
            k=len(pencil[l]);dv={}
            for j,i in d.items():
                lo=max(0,12+(k-1)*j-sum(max(self.z[h]) for h in pencil[l]))
                hi=12+(k-1)*j-sum(max(j,min(self.z[h])) for h in pencil[l])
                v=var(0,max(0,hi)); dv[j]=v
                row({v:1,i:-hi},hi=0)
                if lo: row({v:1,i:-lo},lo=0)
                self.V[i]=(k-1)*j**3; self.V[v]=-3*j*j
                self.P[i]=comb(j,2)+(k-1)*comb(j,3);self.P[v]=-comb(j,2)
            self.dv[l]=dv
            row(add({v:1 for v in dv.values()},mul(1-k,b[l]),*(c[h] for h in pencil[l])),12,12)
        # One shared allocation on each [p,E]; no integer assumption on witnesses.
        for p in P:
            s={e:var(0,12) for e in P if e!=p}
            row(add({v:1 for v in s.values()},*(b[p|e] for e in s)),12,12)
            for h in H:
                if not p&h: continue
                es=[e for e in s if e&h]
                base=add(*(b[p|e] for e in es))
                row(add(c[h],mul(-1,base)),lo=0)  # [p,H]
                row(add({s[e]:1 for e in es},base,mul(-1,c[h])),lo=0)
        # [empty,G]; the other nontrivial intervals are precisely [L,E],
        # already imposed by delta >= 0 (the pencil parts partition E-L).
        for g in H+[E]:
            w={e:var(0,12) for e in P if e&g}
            row(add({v:1 for v in w.values()},mul(-1,c.get(g,{}))),12 if g==E else 0,12 if g==E else 0)
            for t in (L+H if g==E else inside[g]):
                row(add({w[e]:1 for e in w if e&t},mul(-1,(b if t in b else c)[t])),lo=0)
        # Needed for height 5 mark when no tallest plane was prescribed.
        if T is None:
            row({d[maxh]:1 for d in self.z.values() if maxh in d},lo=1)
        # No support filter anywhere.
        row(self.V,lo=1-12**3)
    def matrices(self):
        rr=[];cc=[];dd=[];lo=[];hi=[]
        for r,(d,l,h) in enumerate(self.rows):
            lo.append(l);hi.append(h)
            for i,v in d.items():
                if v: rr.append(r);cc.append(i);dd.append(v)
        A=coo_matrix((dd,(rr,cc)),shape=(len(lo),len(self.lb))).tocsc()
        return A,np.array(lo),np.array(hi)
    def run(self,secs=4,integer=True):
        A,lo,hi=self.matrices()
        obj=np.zeros(len(self.lb))
        for i,v in self.P.items(): obj[i]=v
        # The cutoff is an actual feasibility constraint, not a heuristic.
        cutoff=LinearConstraint(obj,-np.inf,-1-comb(11,3))
        return milp(obj,integrality=self.integral if integer else None,
                    bounds=Bounds(self.lb,self.ub),
                    constraints=[LinearConstraint(A,lo,hi),cutoff],
                    options={'time_limit':secs,'mip_rel_gap':0})
'''
(work/"model.py").write_text(src)
print("WORK",work)
exec(compile(src,"model.py","exec"))
from collections import Counter
ss=list(shards())
print("flats, automorphisms:",len(L),len(H),len(aut))
print("shards by marked line and height:",Counter((name(B),u) for B,u,T in ss))
for B,u,T in [t for t in ss if t[1]==6]:
    m=Model(B,u,T)
    lp=m.run(integer=False)
    ip=m.run(secs=8)
    print("B",name(B),"u",u,"root",lp.status,None if lp.fun is None else round(165+lp.fun,3),
          "MIP",ip.status,"dual",getattr(ip,"mip_dual_bound",None),"nodes",getattr(ip,"mip_node_count",None),flush=True)
    if ip.x is not None:
        print("INCUMBENT",[(name(l),j) for l,d in m.y.items() for j,i in d.items() if j and ip.x[i]>.5],
              [(name(h),j) for h,d in m.z.items() for j,i in d.items() if j and ip.x[i]>.5],flush=True)
```
