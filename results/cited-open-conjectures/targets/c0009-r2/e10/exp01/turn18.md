```python
import itertools as it
import time
from collections import Counter
import networkx as nx
from pysat.solvers import Minicard

# Classify the dense end for arbitrary six-vertex remainders, not just
# known cores. Use a minimum-deficit five-cycle; at density 200 there
# can be at most four vertices with fewer than two neighbors on it.
start = time.monotonic()
pairs = list(it.combinations(range(32), 2))
D5 = [tuple((a+b*i)%5 for i in range(5)) for a in range(5) for b in (-1,1)]

def weak(n,r):
    for cuts in it.combinations(range(n+r-1),r-1):
        yield tuple(b-a-1 for a,b in zip((-1,)+cuts,cuts+(n+r-1,)))

def signatures(D):
    # Three C5s disjoint apart from the two degree-13 endpoints give
    # min cycle deficit k <= D//3 (match an independent triple in T
    # into each neighborhood using the red-clique bound and Hall).
    for k in range(3,D//3+1):
        for d in weak(k,5):
            if d!=min(tuple(d[i] for i in f) for f in D5):continue
            stab=[f for f in D5 if tuple(d[i] for i in f)==d]
            for z in range((k-1)//2+1):
                for s in weak(k-1-2*z,5):
                    if s!=min(tuple(s[i] for i in f) for f in stab):continue
                    t=[a+b for a,b in zip(d,s)]
                    n=tuple((13-sum(t)+2*(t[(i-2)%5]+t[(i+2)%5]))//2 for i in range(5))
                    if min(n)<1:continue
                    assert sum(n)+sum(s)+z==32
                    assert all(n[i-1]+n[(i+1)%5]+s[i]==13-d[i] for i in range(5))
                    # Replacing cycle vertex i by any ordinary vertex
                    # of class i proves that vertex's deficit is >=d[i].
                    base=sum(a*b for a,b in zip(n,d))
                    if base<=D:yield k,d,s,z,n,base

class Instance:
    def var(self):
        self.nv+=1
        return self.nv
    def add(self,*ls):
        if 1 in ls:return
        z=set(ls)-{-1}
        if not any(-a in z for a in z):self.sol.add_clause(sorted(z))
    def both(self,p,q):
        if p==-1 or q==-1 or p==-q:return -1
        if p==1 or p==q:return q
        if q==1:return p
        key=tuple(sorted((p,q)))
        if key not in self.aux:
            f=self.var();self.aux[key]=f
            self.add(-f,p);self.add(-f,q);self.add(f,-p,-q)
        return self.aux[key]
    def atmost(self,row,b):
        b-=row.count(1);row=[p for p in row if abs(p)!=1]
        if b<0:self.add()
        elif b<len(row):self.sol.add_atmost(row,b)
    def E(self,i,j):
        return self.edges[min(i,j),max(i,j)]
    def __init__(self,sig,e0):
        self.sig=sig
        k,d,s,z,n,base=sig
        D=416-2*e0
        self.nv=1;self.sol=Minicard();self.sol.add_clause([1]);self.aux={}
        grp=[];anc=[]
        for i,a in enumerate(n):
            anc.append(len(grp));grp.extend([i]*a)
        cut=len(grp)
        exc=[i for i in range(5) for _ in range(s[i])]+[-1]*z
        self.cap=[13-d[i] for i in grp]+[13]*len(exc)
        self.edges={};self.free=[]
        for i,j in pairs:
            if j<cut:
                ok=(grp[i]-grp[j])%5 in (1,4)
                p=-1 if not ok else 1 if i in anc or j in anc else self.var()
            elif i<cut:
                a=exc[j-cut]
                if i in anc:p=1 if grp[i]==a else -1
                elif a>=0 and (grp[i]-a)%5 in (1,4):p=-1
                else:p=self.var();self.free.append(p)
            else:
                p=-1 if exc[i-cut]==exc[j-cut]>=0 else self.var()
                if p!=-1:self.free.append(p)
            self.edges[i,j]=p
        # Identical ordinary anchor neighborhoods: sort the other vertices
        # of each class lexicographically by their complete exception masks.
        for i in range(1,cut):
            if grp[i]!=grp[i-1] or i-1 in anc:continue
            a=[self.E(i-1,x) for x in range(cut,32)]
            b=[self.E(i,x) for x in range(cut,32)]
            same=1
            for u,v in zip(a,b):
                self.add(-same,-u,v)
                if u==v:continue
                if u==-v:break
                eq=self.var()
                self.add(-eq,-u,v);self.add(-eq,u,-v)
                self.add(eq,-u,-v);self.add(eq,u,v)
                same=self.both(same,eq)
        # For a compatible ordinary pair only exceptions can be common
        # neighbors. All other ordinary nonedges have a common anchor.
        for i,j in pairs:
            b=self.E(i,j)
            if j<cut:
                if (grp[i]-grp[j])%5 not in (1,4):continue
                co=[self.both(self.E(i,x),self.E(j,x)) for x in range(cut,32)]
            else:
                co=[self.both(self.E(i,x),self.E(j,x)) for x in range(32) if x not in (i,j)]
            for c in co:self.add(-c,-b)
            self.add(b,*co)
        self.atmost([-x for x in self.edges.values()],496-e0)
        self.row=[[self.E(i,j) for j in range(32) if i!=j] for i in range(32)]
        for i,r in enumerate(self.row):
            self.atmost(r,self.cap[i])
            self.atmost([-p for p in r],31-self.cap[i]+D-base)
        self.flags={};self.marked=False;self.models=0
    def leq_degree(self,i,h):
        # Flag => degree <= h. Only positive occurrences are used in
        # disjunctions, so this implication suffices for lazy cycle cuts.
        key=i,h
        if key not in self.flags:
            r=self.row[i];b=h-r.count(1);a=[p for p in r if abs(p)!=1]
            if b<0:return -1
            if b>=len(a):return 1
            v=self.var();copies=[v]
            for _ in range(len(a)-b-1):
                y=self.var();self.add(-y,v);self.add(y,-v);copies.append(y)
            self.atmost(a+copies,len(a))
            self.flags[key]=v
        return self.flags[key]
    def force_mark(self):
        marks=[]
        full={}
        for i in range(32):
            if self.cap[i]<13:continue
            v=self.var();full[i]=v
            r=[-p for p in self.row[i]]
            b=18-r.count(1);a=[p for p in r if abs(p)!=1]
            if b<0:self.add(-v);continue
            if b<len(a):
                copies=[v]
                for _ in range(len(a)-b-1):
                    y=self.var();self.add(-y,v);self.add(y,-v);copies.append(y)
                self.atmost(a+copies,len(a))
        for i,j in pairs:
            if i in full and j in full:
                marks.append(self.both(self.both(full[i],full[j]),self.E(i,j)))
        self.add(*marks);self.marked=True
    def solve(self,deadline,visit):
        k=self.sig[0]
        while time.monotonic()<deadline:
            self.sol.conf_budget(3000)
            ok=self.sol.solve_limited()
            if ok is None:continue
            if not ok:return True
            self.models+=1
            vals=set(self.sol.get_model());adj=[0]*32
            for (i,j),p in self.edges.items():
                if p in vals:adj[i]|=1<<j;adj[j]|=1<<i
            deg=[a.bit_count() for a in adj]
            assert all((adj[i]>>j&1)==(not bool(adj[i]&adj[j])) for i,j in pairs)
            assert all(d<=c for d,c in zip(deg,self.cap))
            if not any(deg[i]==deg[j]==13 and adj[i]>>j&1 for i,j in pairs):
                assert not self.marked
                self.force_mark();continue
            def indy(av,t):
                if len(t)==14:return t
                while len(t)+av.bit_count()>=14:
                    b=av&-av;av-=b;i=b.bit_length()-1
                    q=indy(av&~adj[i],t+[i])
                    if q:return q
            q=indy((1<<32)-1,[])
            if q:
                self.add(*(self.E(i,j) for i,j in it.combinations(q,2)));continue
            # Find low-deficit cycles directly: v is the least member,
            # and both its neighbors are higher. Add several cuts per model.
            count=0
            for v in range(32):
                nb=[j for j in range(v+1,32) if adj[v]>>j&1]
                for a,b in it.combinations(nb,2):
                    x=adj[a]&~((1<<(v+1))-1)
                    while x:
                        p=x&-x;x-=p;i=p.bit_length()-1
                        y=adj[i]&adj[b]&~((1<<(v+1))-1)
                        while y:
                            p=y&-y;y-=p;j=p.bit_length()-1
                            cyc=(v,a,i,j,b)
                            if len(set(cyc))<5 or sum(13-deg[h] for h in cyc)>=k:continue
                            self.add(*[-self.E(cyc[h-1],cyc[h]) for h in range(5)],
                                     *[self.leq_degree(h,deg[h]-1) for h in cyc])
                            count+=1
                            if count==16:break
                        if count==16:break
                    if count==16:break
                if count==16:break
            if count:continue
            visit(adj)
            self.add(*[-p if p in vals else p for p in self.free])
        return False

# Verify that the CNF accepts a known maximal graph with k>=3, rather
# than relying exclusively on negative tests of its incidence encoding.
# Balanced Wagner weights (4,...,4) have no degree-13 marked edge, so
# instead find a marked Wagner profile whose minimum weight is at least 2.
wes=[(i,j) for i,j in it.combinations(range(8),2) if 3<=j-i<=5]
wg=nx.Graph(wes)
def positive_fixture():
    for v in (3,4):
        A,B=tuple(wg[0]),tuple(wg[v]);T=tuple(sorted(set(wg)-set(A)-set(B)))
        side=[tuple(t+2 for t in a) for a in weak(7,3)]
        for a,b,t in it.product(side,side,(2,3,4)):
            w=[0]*8
            for i,h in zip(A+B+T,a+b+(t,6-t)):w[i]=h
            if max(sum(w[(i+j)%8] for j in range(3)) for i in range(8))>13:continue
            e=sum(w[i]*w[j] for i,j in wes)
            if e<195:continue
            # Find a minimum cycle transversal. Build its canonical
            # labeling exactly as the model does, including mask sorting.
            cycles=[p for p in it.permutations(range(8),5)
                    if p[0]==min(p) and p[1]<p[-1] and all(wg.has_edge(p[i-1],p[i]) for i in range(5))]
            deg=[sum(w[j] for j in wg[i]) for i in range(8)]
            C=min(cycles,key=lambda c:sum(13-deg[i] for i in c))
            k=sum(13-deg[i] for i in C)
            if k<3:continue
            blocks=[[] for _ in C];extra=[]
            for h in range(8):
                ns={j for j,x in enumerate(C) if wg.has_edge(x,h)}
                if len(ns)==2:
                    i=next(i for i in range(5) if ns=={(i-1)%5,(i+1)%5})
                    blocks[i]+=[h]*w[h]
                else:extra.extend([(next(iter(ns),-1),h)]*w[h])
            extra.sort(key=lambda t:(t[0] if t[0]>=0 else 5,t[1]))
            labels=[]
            for h,block in zip(C,blocks):
                block.remove(h)
                labels.extend([h]+sorted(block,key=lambda x:tuple(wg.has_edge(x,y) for _,y in extra)))
            labels.extend(y for _,y in extra)
            d=tuple(13-deg[h] for h in C)
            s=tuple(sum(h==i for h,_ in extra) for i in range(5))
            n=tuple(len(block)+1 for block in blocks)
            sig=k,d,s,sum(h==-1 for h,_ in extra),n,sum(x*y for x,y in zip(n,d))
            m=Instance(sig,e);m.force_mark()
            for i,j in pairs:m.add(m.E(i,j) if wg.has_edge(labels[i],labels[j]) else -m.E(i,j))
            assert m.sol.solve()
            got=[]
            assert m.solve(time.monotonic()+8,lambda adj:got.append(sum(x.bit_count() for x in adj)//2))
            assert got==[e]
            m.sol.delete()
            return w,e,k
    raise AssertionError("no positive fixture")

print("pinned positive fixture (Wagner sizes, edges, minimum C5 deficit):",positive_fixture(),flush=True)
for e0,cutoff in [(200,110),(199,200),(198,254)]:
    sigs=sorted(signatures(416-2*e0),key=lambda p:(-p[-1],p))
    print("density >=",e0,"signatures by minimum deficit",dict(Counter(p[0] for p in sigs)),flush=True)
    records=[];out=Counter();witnesses=0;tested=0
    def visit(adj):
        global witnesses
        witnesses+=1
        uniq=list(dict.fromkeys(adj));ix=[adj.index(a) for a in uniq]
        h=nx.Graph()
        for i,a in enumerate(uniq):h.add_node(i,weight=adj.count(a))
        for i,j in it.combinations(range(len(ix)),2):
            if adj[ix[i]]>>ix[j]&1:h.add_edge(i,j)
        e=sum(x.bit_count() for x in adj)//2
        for b,g in records:
            if b==e and len(h)==len(g) and nx.is_isomorphic(h,g,node_match=lambda a,b:a["weight"]==b["weight"]):
                return
        records.append((e,h))
        if len(records)<=8:
            print("surviving unordered graph:",e,"edges; quotient",sorted(h.edges()),
                  "weights",[h.nodes[i]["weight"] for i in h],flush=True)
    pending=[]
    for sig in sigs:
        if time.monotonic()-start>cutoff:break
        m=Instance(sig,e0)
        ok=m.solve(min(start+cutoff,time.monotonic()+2),visit)
        tested+=1
        if ok:out[sig[0]]+=1;m.sol.delete()
        else:pending.append((sig,m))
    for sig,m in pending:
        if time.monotonic()-start<cutoff:
            if m.solve(min(start+cutoff,time.monotonic()+6),visit):out[sig[0]]+=1
        m.sol.delete()
    print("density >=",e0,"completed",sum(out.values()),"/",len(sigs),
          "attempted",tested,"completed by k",dict(out),
          "distinct survivors by (edges,core size)",dict(Counter((e,len(g)) for e,g in records)),
          "raw surviving assignments",witnesses,"elapsed",round(time.monotonic()-start,1),flush=True)
```
