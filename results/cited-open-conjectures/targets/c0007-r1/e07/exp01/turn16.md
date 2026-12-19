```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from math import comb
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# At 87 edges, propagate the four minimum-degree profiles from turn 15
# through EVERY degree-six vertex, rather than fixing only one of them.
# A low vertex has two maximal blue cliques through it. The intersection
# consists of itself and its true twins (the isolated red neighbours in
# its profile, each with zero hits outside the closed neighbourhood).
#
# Type 63 with four degree-seven neighbours: a triple of true twins
# forms an isolated K3 in the low graph; its four high neighbours induce
# two disjoint blue edges. Every other low vertex belongs to exactly one
# all-low K5. In that K5 each twin class of size c has two private,
# mutually blue neighbours outside the K5, both of degree 5+c. Distinct
# classes have disjoint private pairs, since each private vertex sees
# precisely its own class in the K5.
#
# A red K4 exists in the other 20 vertices and must meet every private
# pair. Thus each all-low K5 has at most four twin classes, hence at
# least one nonsingleton class. Singleton classes have two low private
# neighbours; their maximal K3 joins three distinct all-low K5s.
# Choosing one nonsingleton representative per K5 and one per isolated
# triple gives an independent blue set, so there are at most four blocks.

start=monotonic()
L3=[0,0,0,1,2,4,6,9,12,16,20,29,37]
L4=[0,0,0,0,1,2,3,5,7,9,12,15,18,22,26,30,39,47,58]
L5=[0,0,0,0,0,1,2,3,4,6,8,10,12,15,18,21,24,28,32,36,40,49,57,66,74,87]
M=[0,0,5,12,18,25]
def cap(n): return comb(n,2) if n<5 else 4*n-10

parts=((2,3),(1,1,3),(1,2,2),(1,1,1,2))
def templates():
    for nb in range(1,5):
        for z in range(nb+1):
            w=nb-z
            for bs in combinations_with_replacement(parts,z):
                counts=[b.count(1) for b in bs]
                triples=list(combinations(range(z),3))
                for mult in product(range(4),repeat=len(triples)):
                    if any(sum(m for m,t in zip(mult,triples) if i in t)!=counts[i]
                           for i in range(z)):continue
                    yield bs,w,tuple(t for t,m in zip(triples,mult) for _ in range(m))

def rup(C,proof):
    with Solver(name='m22',bootstrap_with=C) as s:
        n=0
        for line in proof:
            w=line.split()
            if not w or w[0]=='d':continue
            c=list(map(int,w));assert c.pop()==0
            assert not s.propagate(assumptions=[-a for a in c])[0],n
            s.add_clause(c);n+=1
            if not c:return n
        assert not s.propagate()[0]
        return n

class F:
    def __init__(self,bs,w,triples):
        self.p=IDPool()
        self.T=self.p.id();self.F=-self.T
        self.C=[[self.T]];self.mem={}
        low=5*len(bs)+3*w
        V=self.V=tuple(range(25)); H=V[low:];self.H=H
        B=self.B={e:self.F for e in combinations(V,2)}
        def ed(i,j):return B[min(i,j),max(i,j)]
        def setedge(i,j,v):B[min(i,j),max(i,j)]=v
        def es(q):return [ed(i,j) for i,j in combinations(q,2)]
        def bluecl(q):
            for i,j in combinations(q,2):setedge(i,j,self.T)
        for i,j in combinations(H,2):setedge(i,j,self.p.id())
        self.rows=[]
        required=[]
        def row(cls,k,d,group):
            a=[self.p.id() for j in H];self.rows.append(a)
            self.exact(a,k)
            for x,j in zip(a,H):
                for i in cls:setedge(i,j,x)
            required.append((a,d,group,k))
            return a
        reps=[];singles=[]
        for i,b in enumerate(bs):
            block=V[5*i:5*i+5];bluecl(block)
            last=0;ss=[];rs=[]
            for c in b:
                cls=block[last:last+c];last+=c;reps.append(cls[0])
                if c==1:ss.append(cls[0])
                else:rs.append(row(cls,2,5+c,i))
            for col in zip(*rs):self.bound(col,1)
            singles.append(ss)
        for t in triples:bluecl([singles[i].pop() for i in t])
        assert all(not a for a in singles)
        for i in range(w):
            cls=V[5*len(bs)+3*i:5*len(bs)+3*i+3]
            reps.append(cls[0]);bluecl(cls);row(cls,4,7,len(bs)+i)

        # Remaining high vertices can be freely permuted: sort columns
        # of the low-high incidence matrix lexicographically.
        for j in range(len(H)-1):
            same=self.T
            for a in self.rows:
                self.cl(-same,-a[j],a[j+1])
                same=self.AND([same,self.OR([-a[j],a[j+1]]),self.OR([a[j],-a[j+1]])])
        deg={}
        for i in H:
            # Distinct twin edges may have the same literal: they are
            # separate summands. Sorting gates, not sets of literals,
            # are used for weighted vertex degrees.
            deg[i]=self.sort([ed(i,j) for j in V if i!=j])
            self.cl(self.ge(deg[i],7));self.cl(-self.ge(deg[i],14))
        for a,d,g,k in required:
            for j,b in zip(H,a):
                self.cl(-b,self.ge(deg[j],d));self.cl(-b,-self.ge(deg[j],d+1))
            for ix,j in enumerate(H):
                into=self.sort([self.AND([a[h],ed(j,v)]) for h,v in enumerate(H) if v!=j])
                # The two private high vertices form K2; the four high
                # neighbours of an isolated triple induce a matching.
                self.cl(-a[ix],self.ge(into,1));self.cl(-a[ix],-self.ge(into,2))
        used=sum(B[i,j]==self.T for i,j in combinations(V[:low],2))
        cross=sum(2*sum(c for c in b if c>1) for b in bs)+12*w
        mH=87-used-cross
        self.exact(es(H),mH)
        if mH< L5[len(H)] or mH>cap(len(H)):self.cl()

        for k in range(5):
            for A in combinations(reps,k):
                if any(x==self.T for x in es(A)):continue
                common={j:self.AND(-ed(i,j) for i in A) for j in H}
                if k:self.bound(list(common.values()),M[5-k])
                for J in combinations(H,5-k):
                    self.cl(*(-common[j] for j in J),*es(J))
        # Count red common neighbourhoods of all pairs, including high
        # pairs. For pairs of high vertices include repeated low twins.
        for i,j in combinations(V,2):
            if ed(i,j)==self.T:continue
            rr=[self.AND([-ed(i,k),-ed(j,k)]) for k in V if k!=i and k!=j]
            self.bound(rr,12,[ed(i,j)])
        # Every blue K6 already violates ordered AP6, in every order.
        # Low-containing K6 are impossible unless high vertices join a
        # shared low clique; enumerating those not immediately broken by
        # a fixed red edge is cheap at this size.
        for q in combinations(V,6):
            e=es(q)
            if self.F not in e:self.cl(*(-b for b in e))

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
        if k not in self.mem:
            z=self.mem[k]=self.p.id();self.C.append([-z,*k])
            self.C.extend([[z,-i] for i in k])
        return self.mem[k]
    def AND(self,ls):return -self.OR(-x for x in ls)
    def bound(self,ls,k,guard=()):
        ls=list(ls);k-=ls.count(self.T)
        ls=[v for v in ls if abs(v)!=self.T]
        if self.T in guard or k>=len(ls):return
        g=[a for a in guard if a!=self.F]
        if k<0:self.cl(*g);return
        self.C.extend(g+c for c in CardEnc.atmost(ls,k,vpool=self.p,encoding=EncType.seqcounter).clauses)
    def exact(self,x,k):
        self.bound(x,k);self.bound([-a for a in x],len(x)-k)
    def ge(self,u,k):return self.T if k<=0 else self.F if k>len(u) else u[k-1]
    def sort(self,x):
        if not x:return []
        def merge(a):
            if len(a)==1:return a
            h=len(a)//2
            q=list(zip(a[:h],a[h:]))
            return merge([self.OR(v) for v in q])+merge([self.AND(v) for v in q])
        def net(a):
            if len(a)==1:return a
            h=len(a)//2
            return merge(net(a[:h])+net(a[h:])[::-1])
        return net(x+[self.F]*((1<<(len(x)-1).bit_length())-len(x)))[:len(x)]
    def separate(self,pos):
        V=self.V;B=self.B
        blue={e for e,x in B.items() if x in pos}
        ed=lambda i,j:B[min(i,j),max(i,j)]
        rr={i:{j for j in V if i!=j and ed(i,j) not in pos} for i in V}
        old=len(self.C)
        for k in (1,2,3):
            for q in combinations(V,k):
                if any(e in blue for e in combinations(q,2)):continue
                U=tuple(sorted(set.intersection(*(rr[i] for i in q))))
                guard=[ed(i,j) for i,j in combinations(q,2)]+[ed(i,j) for i in q for j in U]
                if len(U)>M[5-k]:
                    self.cl(*guard);continue
                if k==3:continue
                es=[ed(i,j) for i,j in combinations(U,2)]
                e=sum(v in pos for v in es)
                lb=(L4 if k==1 else L3)[len(U)]
                if e<lb:self.bound([-a for a in es],len(es)-lb,guard)
                if e>cap(len(U)):self.bound(es,cap(len(U)))
                if k==2 and len(U)==12:
                    for j in set(V)-set(U):
                        x=[ed(i,j) for i in U]
                        if e+sum(a in pos for a in x)>42:self.bound(es+x,42)
        return len(self.C)-old

def order_test(blue,budget):
    # Variables encode a strict linear order of the labelled graph. For
    # each oriented simple blue path A,F,B,E,C,D, forbid A<B<C<D<E<F.
    V=tuple(range(25));p=IDPool()
    lt={e:p.id() for e in combinations(V,2)}
    def less(i,j):return lt[i,j] if i<j else -lt[j,i]
    C=[]
    for i,j,k in combinations(V,3):
        C.extend([[-lt[i,j],-lt[j,k],lt[i,k]],[lt[i,j],lt[j,k],-lt[i,k]]])
    adj={i:{j for j in V if tuple(sorted((i,j))) in blue} for i in V}
    for i,j in combinations(V,2):
        if adj[i]-{j}==adj[j]-{i}:C.append([lt[i,j]])
    def dfs(w):
        if len(w)==6:
            a,f,b,e,c,d=w
            C.append([-less(i,j) for i,j in zip((a,b,c,d,e),(b,c,d,e,f))])
            return
        for v in adj[w[-1]]-set(w):dfs(w+(v,))
    for i in V:dfs((i,))
    with Solver(name='g4',bootstrap_with=C,with_proof=True) as s:
        s.conf_budget(budget)
        res=s.solve_limited()
        if res is None:return 'unknown',None
        if res is False:return 'RUP',rup(C,s.get_proof() or [])
        pos=set(s.get_model())
        order=sorted(V,key=lambda i:sum(less(j,i) in pos for j in V if j!=i))
        BB={(i,j) for i,j in combinations(V,2) if order[j] in adj[order[i]]}
        nr=sum(all(e not in BB for e in combinations(q,2)) for q in combinations(V,5))
        nb=sum({(a,f),(b,f),(b,e),(c,e),(c,d)}<=BB for a,b,c,d,e,f in combinations(V,6))
        assert not nr and not nb and len(BB)==87
        return 'WITNESS',(hex(sum(1<<j for j,e in enumerate(combinations(V,2)) if e not in BB)),nr,nb)

jobs=list(templates())
jobs.sort(key=lambda t:(25-5*len(t[0])-3*t[1],t))
print("all possible low-block templates",len(jobs),
      "by (K5 blocks,twin triples)",dict(Counter((len(b),w) for b,w,t in jobs)),flush=True)
closed=[];pending=[];ordered_checks=0
for h,(bs,w,t) in enumerate(jobs):
    if monotonic()-start>242:break
    f=F(bs,w,t)
    key=(bs,w,t)
    with Solver(name='g4',bootstrap_with=f.C) as s:
        for iteration in range(20):
            s.conf_budget(5500)
            res=s.solve_limited()
            if res is not True:break
            pos=set(s.get_model());old=len(f.C)
            if f.separate(pos):
                s.append_formula(f.C[old:])
            elif ordered_checks<5 and monotonic()-start<210:
                blue={e for e,x in f.B.items() if x in pos}
                assert len(blue)==87
                status,detail=order_test(blue,20000)
                print("full graph order test",key,status,detail,flush=True)
                ordered_checks+=1
                if status=='WITNESS':raise SystemExit
                if status!='RUP':break
                f.cl(*( -x if x in pos else x for x in f.B.values() if abs(x)!=f.T))
                s.add_clause(f.C[-1])
            else:break
            if monotonic()-start>237:res=None;break
        else:res=None
    if res is False:
        with Solver(name='g4',bootstrap_with=f.C,with_proof=True) as s:
            s.conf_budget(20000)
            if s.solve_limited() is False:
                na=rup(f.C,s.get_proof() or [])
                closed.append(key)
                print("checked template UNSAT",key,"RUP",na,flush=True)
                continue
    pending.append(key)
    print("open template",key,"iterations",iteration+1,flush=True)
print("87-edge coverage: checked",len(closed),"open attempted",len(pending),
      "not attempted",len(jobs)-len(closed)-len(pending),flush=True)
```
