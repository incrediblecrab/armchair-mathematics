```python
from itertools import combinations
from time import monotonic
from math import comb
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Tighten the edge-budget prerequisite at its bottleneck: an 18-vertex
# red neighbourhood of a degree-six vertex of the proposed 25-avoider.
# It avoids red K4 and blue AP6. Apply the SAME tail cuts and maximal-
# minimum separator inside that neighbourhood, now with a red triangle.
# Such a neighbourhood with 58 blue edges was needed by the first
# 87-edge profile. Do not infer exclusion of all 87-edge profiles from
# exclusion of that one profile.
L3=[0,0,0,1,2,4,6,9,12,16,20,29,37]
L4=[0,0,0,0,1,2,3,5,7,9,12,15,18,22,26,30,39,47,58]
start=monotonic()

class Case:
    def __init__(self,n=18):
        self.pool=IDPool()
        self.T=self.pool.id(); self.F=-self.T
        self.C=[[self.T]]; self.cache={}
        V=self.V=tuple(range(1,n+1))
        E=tuple(combinations(V,2))
        B=self.B={e:self.pool.id() for e in E}
        def edge(i,j):return B[min(i,j),max(i,j)]
        def edges(q):return [B[e] for e in combinations(q,2)]
        def red(q):return self.AND(-x for x in edges(q))
        for q in combinations(V,4):self.cl(*edges(q))

        def step(X,d,base):
            Y={}
            a=int(d[0]=='c')
            for i in V:
                line=[e for e in E if e[a]==i]
                if d[1]=='-':line.reverse()
                w=self.F
                for e in line:
                    Y[e]=self.AND([w,base[e]])
                    w=self.OR([w,X[e]])
            return Y
        X=B
        for d in ('r+','c-','r+'):X=step(X,d,B)
        W=X
        for x in step(W,'c-',B).values():self.cl(-x)
        self.slot=[]
        for dirs in (('r+','c-','r+','c+'),('c+','r-','c+','r+')):
            X=B; ss=[]
            for h,d in enumerate(dirs):
                a=int(d[0]=='c')
                ss.extend(self.OR(X[e] for e in E if e[a]==i) for i in V)
                if h<3:X=step(X,d,X)
            ss=[x for x in ss if x!=self.F]
            assert len(ss)==62
            self.slot.append(self.sort([-x for x in ss]))

        er=tr=self.F
        for t in V:
            er=self.OR([er,*(red((i,t)) for i in V if i<t)])
            tr=self.OR([tr,*(red(q+(t,)) for q in combinations(V[:t-1],2))])
            H={j:self.OR(W[b,j] for b in range(t+1,j)) for j in V if j>t}
            for h in H.values():self.cl(-tr,-h)
            self.cl(-er,-self.ge(self.sort(H.values()),6))
            for i,j in combinations(H,2):self.cl(-er,-H[i],-H[j],B[i,j])

        deg=self.deg={i:self.sort([edge(i,j) for j in V if j!=i]) for i in V}
        for D in deg.values():self.cl(self.ge(D,5))
        self.min6=self.AND(self.ge(D,6) for D in deg.values())
        self.tot=self.sort(B.values())
        # For EVERY vertex, keep the exact blue-edge count of its red
        # neighbourhood. Also enforce the common-red-neighbour cap for
        # red pairs, and the 13-vertex extension bound of a 12-neighbourhood.
        self.rned={}
        for i in V:
            hits={e:self.AND([B[e],-edge(i,e[0]),-edge(i,e[1])])
                  for e in E if i not in e}
            rr=self.rned[i]=self.sort(hits.values())
            for d in range(5,18):
                active=self.AND([self.ge(deg[i],d),-self.ge(deg[i],d+1)])
                r=n-1-d
                self.cl(-active,self.ge(rr,L3[r]))
                self.cl(-active,-self.ge(rr,min(comb(r,2),4*r-10) + 1
                                          if r>=5 else comb(r,2)+1))
            for j in V:
                if i==j:continue
                common=[self.AND([-edge(i,k),-edge(j,k)]) for k in V if k not in (i,j)]
                if i<j:self.cl(edge(i,j),-self.ge(self.sort(common),6))
                # With d(i)=5 and ij blue, N_R(i)+j has 13 vertices.
                x=self.sort([self.AND([-edge(i,k),edge(j,k)]) for k in V if k not in (i,j)])
                for a in (37,38):
                    self.cl(self.ge(deg[i],6),-edge(i,j),-self.ge(rr,a),-self.ge(x,43-a))

        # p = largest least vertex of a red triangle. Generate *all*
        # p-branches; use no prior range cutoff. Whenever p>=6, [1,p]
        # contains a red edge. Its blue-union contraction into the
        # strict suffix is triangle-free and AP6-free. In fact every
        # red prefix pair separately gives such a contraction.
        self.pb={}; later=self.F
        for p in reversed(V):
            S=V[p:]; P=V[:p]
            loc=self.OR(red((p,)+q) for q in combinations(S,2))
            g=self.pb[p]=self.AND([loc,-later])
            later=self.OR([later,loc])
            if g==self.F:continue
            for q in combinations(S,3):self.cl(-g,*edges(q))
            r=len(S)
            if r>12 or (p>=6 and r==12):
                self.cl(-g);continue
            inside=self.sort(edges(S))
            self.cl(-g,self.ge(inside,L3[r]))
            if p<6:continue
            cover={j:self.OR(edge(i,j) for i in P) for j in S}
            uc=self.sort(cover.values())
            lo=L3[r+1]
            cap=min(comb(r+1,2),4*(r+1)-10) if r+1>=5 else comb(r+1,2)
            for m in range(L3[r],min(comb(r,2),cap)+1):
                act=self.AND([g,self.ge(inside,m),-self.ge(inside,m+1)])
                self.cl(-act,-self.ge(uc,cap-m+1))
                for i,j in combinations(P,2):
                    u=self.sort([self.OR([edge(i,k),edge(j,k)]) for k in S])
                    self.cl(-act,edge(i,j),self.ge(u,lo-m))
        self.cl(later)

    def cl(self,*ls):
        a=set(ls)
        if self.T in a or any(-i in a for i in a):return
        a.discard(self.F);self.C.append(sorted(a,key=abs))
    def OR(self,ls):
        a=set(ls)
        if self.T in a or any(-i in a for i in a):return self.T
        a.discard(self.F)
        if not a:return self.F
        if len(a)==1:return a.pop()
        k=tuple(sorted(a))
        if k not in self.cache:
            z=self.cache[k]=self.pool.id()
            self.C.append([-z,*k]);self.C.extend([[z,-i] for i in k])
        return self.cache[k]
    def AND(self,ls):return -self.OR(-x for x in ls)
    def ge(self,u,k):return self.T if k<=0 else self.F if k>len(u) else u[k-1]
    def sort(self,x):
        x=list(x)
        if not x:return []
        def merge(a):
            if len(a)==1:return a
            h=len(a)//2
            z=list(zip(a[:h],a[h:]))
            return merge([self.OR(q) for q in z])+merge([self.AND(q) for q in z])
        def net(a):
            if len(a)==1:return a
            h=len(a)//2
            return merge(net(a[:h])+net(a[h:])[::-1])
        return net(x+[self.F]*((1<<(len(x)-1).bit_length())-len(x)))[:len(x)]
    def cert(self,model):
        pos=set(model);blue={e for e,x in self.B.items() if x in pos}
        nr=sum(all(e not in blue for e in combinations(q,2))
               for q in combinations(self.V,4))
        nb=sum({(a,j),(b,j),(b,e),(c,e),(c,d)}<=blue
               for a,b,c,d,e,j in combinations(self.V,6))
        assert nr==nb==0
        return hex(sum(1<<h for h,e in enumerate(self.B) if e not in blue)),len(blue),nr,nb

def rup(C,proof):
    with Solver(name='m22',bootstrap_with=C) as v:
        na=0
        for line in proof:
            w=line.split()
            if not w or w[0]=='d':continue
            c=list(map(int,w));assert c.pop()==0
            assert not v.propagate(assumptions=[-a for a in c])[0],na
            v.add_clause(c);na+=1
            if not c:return na
        assert not v.propagate()[0]
        return na

f=Case()
print("18-vertex neighbourhood formula",len(f.C),"clauses",f.pool.top,"vars",flush=True)
closed=[];pending=[];witness={}
for m in (58,59,60,61,62):
    base=[f.ge(f.tot,m),-f.ge(f.tot,m+1)]
    for deficits in f.slot:
        base.extend([f.ge(deficits,62-m),-f.ge(deficits,63-m)])
    for d in (6,5):
        if monotonic()-start>235:break
        units=base+[f.min6 if d==6 else -f.min6]
        # d=6 means minimum >=6 (the average forces equality).
        branches=[('all',units)]
        idx=0
        while idx<len(branches) and monotonic()-start<245:
            p,u=branches[idx];idx+=1
            C=f.C+[[a] for a in u]
            with Solver(name='g4',bootstrap_with=C,with_proof=True) as s:
                s.conf_budget(14000 if p=='all' else 4500)
                ans=s.solve_limited()
                if ans is True:
                    z=f.cert(s.get_model())
                    assert z[1]==m
                    witness[m,d]=z
                    print("neighbourhood witness ONLY",m,d,p,z,flush=True)
                    break
                if ans is False:
                    steps=rup(C,s.get_proof() or [])
                    closed.append((m,d,p))
                    print("checked neighbourhood UNSAT",m,d,p,steps,flush=True)
                elif p=='all' and m==58:
                    branches.extend((j,u+[f.pb[j]]) for j in range(1,17))
                else:pending.append((m,d,p))
print("closed",closed,"unknown among attempted",pending,
      "realized neighbourhood budgets",list(witness),flush=True)
```
