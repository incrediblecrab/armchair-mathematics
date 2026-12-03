```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from time import monotonic
from math import comb
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# At 87 blue edges the minimum blue degree is exactly six. Reconstruct
# EVERY local profile, then look for a red pair whose common red
# neighbourhood is forced to have twelve vertices. Such a neighbourhood
# has one of the checked 301 ordered colourings. Glue its underlying
# graph into the 25-vertex problem BEFORE choosing a maximal-p placement:
# a checked exclusion here applies to every placement at this budget.
start=monotonic()
L3=[0,0,0,1,2,4,6,9,12,16,20,29,37]
L4=[0,0,0,0,1,2,3,5,7,9,12,15,18,22,26,30,39,47,58]
def cap(n):return comb(n,2) if n<5 else 4*n-10
def card(C,p,x,k,guard=()):
    if k>=len(x):return
    if k<0:C.append(list(guard));return
    C.extend([*guard,*c] for c in CardEnc.atmost(x,k,vpool=p,encoding=EncType.seqcounter).clauses)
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

def catalogue():
    E=tuple(combinations(range(12),2));p=IDPool()
    B={e:p.id() for e in E}
    C=[[B[e] for e in combinations(q,2)] for q in combinations(range(12),3)]
    for a,h,c,d,e,j in combinations(range(12),6):
        C.append([-B[a,j],-B[h,j],-B[h,e],-B[c,e],-B[c,d]])
    card(C,p,list(B.values()),38)
    card(C,p,[-v for v in B.values()],29)
    out=[];counts=[];words=0
    with Solver(name='g4',bootstrap_with=C) as s:
        while s.solve():
            m=set(s.get_model())
            g=nx.Graph();g.add_nodes_from(range(12));g.add_edges_from(e for e,v in B.items() if v not in m)
            for i,G in enumerate(out):
                if nx.is_isomorphic(G,g):counts[i]+=1;break
            else:out.append(g);counts.append(1)
            s.add_clause([-v if v in m else v for v in B.values()]);words+=1
    assert words==301
    print("order-realizable underlying red graphs on 12 vertices:",
          [(g.number_of_edges(),c) for g,c in zip(out,counts)],flush=True)
    return out

def profiles():
    out=[];raw=0
    A=tuple(range(6))
    for idx,g in enumerate(nx.graph_atlas_g()):
        if len(g)!=6:continue
        h=g.number_of_edges()
        if h>8 or any(all(not g.has_edge(i,j) for i,j in combinations(q,2))
                      for q in combinations(A,5)):continue
        deg=tuple(g.degree(i) for i in A)
        cl=[]
        for k in (1,2,3,4,5):
            for q in combinations(A,k):
                if all(g.has_edge(i,j) for i,j in combinations(q,2)):
                    com=sum(all(g.has_edge(i,a) for a in q) for i in A)
                    cl.append((q,com))
        if any(len(q)>=5 for q,_ in cl):continue
        aut=list(nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
        # sum(x)<=8+h since e(R)>=58. Set x_i=deg_i+y_i.
        def ys(left,k):
            if k==0:yield ();return
            for z in range(left+1):
                for w in ys(left-z,k-1):yield (z,)+w
        for y in ys(8-h,6):
            x=tuple(a+b for a,b in zip(deg,y))
            m=87-6-(15-h)-sum(x)
            if not 58<=m<=62 or any(z>7 or 6+v>13 for z,v in zip(y,y)):continue
            if any(sum(x[i] for i in q)<18+com-(0,18,12,5,0)[len(q)] for q,com in cl):continue
            # R+i is AP6-free on 19, even if it is not red-K4-free.
            if any(m+z>66 for z in x):continue
            raw+=1
            if any(tuple(x[t[i]] for i in A)<x for t in aut):continue
            tight=[q for q,com in cl if len(q)==2 and not com and sum(x[i] for i in q)==6]
            out.append((idx,g,x,m,tight))
    print("87: labelled degree allocations",raw,"up to neighbourhood automorphisms",
          [(i,x,m,t) for i,g,x,m,t in out],flush=True)
    return out

class F:
    def __init__(self,g,x,m,anchor,tg):
        self.p=IDPool();self.T=self.p.id();self.F=-self.T
        self.C=[[self.T]];self.mem={}
        A=tuple(range(6));T=tuple(range(6,18));S=tuple(range(18,24))
        R=T+S;v=24;V=tuple(range(25))
        E=tuple(combinations(V,2))
        B=self.B={e:self.p.id() for e in E}
        def edge(i,j):return B[min(i,j),max(i,j)]
        def fix(i,j,blue):B[min(i,j),max(i,j)]=self.T if blue else self.F
        for i,j in combinations(A,2):fix(i,j,not g.has_edge(i,j))
        for i in A:fix(i,v,True)
        for i in R:fix(i,v,False)
        for i,j in combinations(T,2):fix(i,j,not tg.has_edge(i-6,j-6))
        i,j=anchor
        for k in R:
            fix(i,k,k in S[:x[i]])
            fix(j,k,k in S[x[i]:])
        for a in A:
            self.exact([edge(a,k) for k in R],x[a])
        self.exact([B[e] for e in combinations(R,2)],m)
        # Exact prefix/suffix tail bounds are relaxed only by forgetting
        # the interleaving. Every t outside T individually satisfies
        # e(T)+d_B(t,T)<=cap(13), independent of its position.
        eT=66-tg.number_of_edges()
        for a in V:
            if a not in T:self.bound([edge(a,t) for t in T],42-eT)
        for a in R:
            inc=[edge(a,t) for t in V if t!=a]
            self.bound([-b for b in inc],18);self.bound(inc,13)
            ins=[edge(a,t) for t in R if t!=a]
            self.bound([-b for b in ins],12)
            self.bound(ins,m-47)
        for q in combinations(R,4):self.cl(*(B[e] for e in combinations(q,2)))
        for k in (2,3,4):
            for a in combinations(A,k):
                if any(B[e]==self.T for e in combinations(a,2)):continue
                for r in combinations(R,5-k):
                    self.cl(*(B[e] for e in combinations(a+r,2)))
        # Every red pair has a triangle-free common red neighbourhood of
        # size <=12. Every red triangle has <=5 common red neighbours.
        # Apply to all pairs; triangle bounds are lazy to keep CNF small.
        for i,j in E:
            if B[i,j]==self.T:continue
            cs=[self.AND([-edge(i,k),-edge(j,k)]) for k in V if k!=i and k!=j]
            self.bound(cs,12,[B[i,j]])
        # In R every red pair has a blue-complete common neighbourhood.
        for i,j in combinations(R,2):
            if B[i,j]==self.T:continue
            cs=[self.AND([-edge(i,k),-edge(j,k)]) for k in R if k!=i and k!=j]
            self.bound(cs,5,[B[i,j]])
        # Fix equivalent single-vertex transpositions within each of the
        # two S groups by choosing a lex-minimal remaining blue edge word.
        for group in (S[:x[anchor[0]]],S[x[anchor[0]]:]):
            for i,j in combinations(group,2):
                same=self.T
                for k in V:
                    if k in (i,j):continue
                    a,b=edge(i,k),edge(j,k)
                    self.cl(-same,-a,b)
                    same=self.AND([same,self.OR([-a,b]),self.OR([a,-b])])
        self.V=V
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
            z=self.mem[k]=self.p.id()
            self.C.append([-z,*k]);self.C.extend([[z,-i] for i in k])
        return self.mem[k]
    def AND(self,ls):return -self.OR(-x for x in ls)
    def bound(self,ls,k,guard=()):
        ls=list(ls);k-=ls.count(self.T)
        if self.T in guard:return
        guard=[a for a in guard if a!=self.F]
        card(self.C,self.p,[a for a in ls if abs(a)!=self.T],k,guard)
    def exact(self,ls,k):
        self.bound(ls,k);self.bound([-x for x in ls],len(ls)-k)

    def separate(self,model):
        pos=set(model);B=self.B;V=self.V
        yes=lambda e:B[e] in pos
        ba=[{j for j in V if j!=i and yes((min(i,j),max(i,j)))} for i in V]
        rr=[set(V)-{i}-ba[i] for i in V]
        old=len(self.C)
        # Each red neighbourhood of size r has at least L4[r] blue
        # edges. Each pair's common red neighbourhood follows L3.
        # For a discovered set T use heredity: the clause is conditional
        # only on its vertices remaining common red neighbours.
        for q in [(i,) for i in V]+[q for q in combinations(V,2) if not yes(q)]:
            U=sorted(set.intersection(*(rr[i] for i in q)))
            es=[B[e] for e in combinations(U,2)]
            ec=sum(a in pos for a in es)
            lb=(L4 if len(q)==1 else L3)[len(U)]
            ub=cap(len(U))
            if not lb<=ec<=ub:
                guard=[B[e] for e in combinations(q,2)]
                guard.extend(B[min(i,j),max(i,j)] for i in q for j in U)
                self.bound([-a for a in es],len(es)-lb,guard) if ec<lb else self.bound(es,ub,guard)
            if len(q)==2 and len(U)==12:
                for z in V:
                    if z in U:continue
                    hits=[B[min(z,i),max(z,i)] for i in U]
                    if ec+sum(a in pos for a in hits)>42:
                        # U+z is AP6-free regardless of its red adjacency to q.
                        self.bound(es+hits,42)
        for q in combinations(V,3):
            if all(not yes(e) for e in combinations(q,2)):
                U=set.intersection(*(rr[i] for i in q))
                if len(U)>5:
                    for w in combinations(sorted(U),6):
                        self.cl(*(B[e] for e in combinations(q,2)),
                                *(B[min(i,j),max(i,j)] for i in q for j in w))
        for q in nx.find_cliques(nx.Graph([(i,j) for i,j in B if yes((i,j))])):
            for w in combinations(sorted(q),6):
                self.cl(*(-B[e] for e in combinations(w,2)))
        return len(self.C)-old

prof=profiles();cats=catalogue()
done=[];pending=[];feas=[]
for idx,g,x,m,tight in prof:
    if not tight:
        pending.append((idx,x,'no tight R-only anchor'));continue
    for ci,tg in enumerate(cats):
        key=(idx,x,ci)
        if monotonic()-start>242:
            pending.append((key,'unrun'));continue
        f=F(g,x,m,tight[0],tg)
        # Proof after separation is rerun against exactly the final CNF,
        # without retaining an assumption-dependent incremental trace.
        with Solver(name='g4',bootstrap_with=f.C) as s:
            for rounds in range(24):
                s.conf_budget(4200)
                ans=s.solve_limited()
                if ans is not True:break
                model=s.get_model()
                k=len(f.C)
                if not f.separate(model):break
                s.append_formula(f.C[k:])
                if monotonic()-start>239:ans=None;break
            else:ans=None
        if ans is False:
            with Solver(name='g4',bootstrap_with=f.C,with_proof=True) as s:
                s.conf_budget(20000)
                if s.solve_limited() is False:
                    z=rup(f.C,s.get_proof() or [])
                    done.append(key);print("checked unordered exclusion",key,"RUP",z,flush=True)
                else:pending.append((key,'proof budget'))
        elif ans is True:
            pos=set(model)
            mask=sum(1<<j for j,v in enumerate(f.B.values()) if v not in pos)
            feas.append((key,hex(mask)))
            print("unordered projection ONLY",key,hex(mask),flush=True)
        else:
            pending.append((key,'unknown'))
print("87-edge exhaustive profile/anchor results: checked",len(done),
      "feasible unordered",len(feas),"open",pending,flush=True)
```
