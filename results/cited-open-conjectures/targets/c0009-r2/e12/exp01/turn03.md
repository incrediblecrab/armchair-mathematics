```python
from collections import Counter, defaultdict
from itertools import combinations, product
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Solver

# Seven-vertex remainder. In a saturated graph, each t in T has a neighbor
# on each side of the anchor; these two neighbors give a pentagon through uv.
# Choose a maximum-degree-sum pentagon among ALL pentagons containing a
# (13,12) edge. Index it with d[0]=13,d[1]=12. A vertex seeing the same two
# pentagon vertices as representative i can replace i, so has degree <=d[i].
# Replacement cannot destroy the anchor in a strict improvement: d[0]=13
# cannot improve, and a replacement for 1 is adjacent to a 13, hence <=12.
start = monotonic()
def cores():
    for n0,n1 in product(range(1,12),range(1,13)):
        for n2,n3,n4 in product(range(1,13-n0),range(1,8),range(1,14-n1)):
            n=(n0,n1,n2,n3,n4)
            if any(n[i]+n[(i+2)%5]>13 for i in range(5)): continue
            s0,s1=13-n1-n4,12-n0-n2
            for s2 in range(8-n3):
                for s3 in range(8-n3-s2):
                    for s4 in range(8-n3-s2-s3):
                        s=(s0,s1,s2,s3,s4)
                        z=7-n3-s2-s3-s4
                        a=(-1,)*z+tuple(i for i in range(5) for _ in range(s[i]))
                        d=tuple(n[(i-1)%5]+n[(i+1)%5]+s[i] for i in range(5))
                        if max(d)>13 or any(d[i]==d[(i+1)%5]==13 for i in range(5)): continue
                        bound=[]
                        for t in a:
                            adj=sum(n[i]-1 for i in range(5) if (i-t)%5 not in (1,4) or t<0)
                            adj+=(t>=0)
                            adj+=len(a)-(s[t] if t>=0 else 1)
                            bound.append(min(12 if t>=0 and d[t]==13 else 13,adj))
                        caps=[d[i] for i in range(5) for _ in range(n[i])]+bound
                        if sum(caps)-max(0,caps.count(13)-13)<380: continue
                        if any((tuple(d[(i+step*j)%5] for j in range(5)),
                                tuple(n[(i+step*j)%5] for j in range(5))) < (d,n)
                               for i in range(5) for step in (1,-1)
                               if d[i]==13 and d[(i+step)%5]==12): continue
                        yield d,n,a,tuple(bound)

P=sorted(cores(),key=lambda p:(-sum(p[0]),p))
print("seven-case candidate anchored skeletons by pentagon degree sum:",
      sorted(Counter(sum(d) for d,n,a,b in P).items(),reverse=True),flush=True)

class CNF:
    def __init__(self):
        self.cl=[[1]]; self.top=1; self.cache={}
    def var(self):
        self.top+=1
        return self.top
    def add(self,*l):
        q=set(l)
        if 1 not in q and not any(-x in q for x in q):self.cl.append(list(q-{-1}))
    def both(self,x,y):
        if x==-1 or y==-1 or x==-y:return -1
        if x==1 or x==y:return y
        if y==1:return x
        k=tuple(sorted((x,y)))
        if k not in self.cache:
            v=self.var(); self.cache[k]=v
            self.add(-v,x); self.add(-v,y); self.add(v,-x,-y)
        return self.cache[k]
    def atmost(self,x,k):
        k-=x.count(1); x=[v for v in x if abs(v)>1]
        if k<0:self.add()
        elif k==0:
            for v in x:self.add(-v)
        elif k<len(x):
            f=CardEnc.atmost(x,k,top_id=self.top,encoding=EncType.seqcounter)
            self.cl+=f.clauses; self.top=max(self.top,f.nv)
    def lex(self,A,B):
        pre=1
        for x,y in zip(A,B):
            self.add(-pre,-x,y)
            if x!=y:
                neq1=self.both(x,-y); neq2=self.both(-x,y)
                pre=self.both(self.both(pre,-neq1),-neq2)

def build(d,n,a,b):
    c=CNF(); g=[]; cls=[]; rep=set()
    for i,ni in enumerate(n):
        base=len(cls); g.append(list(range(base,base+ni)))
        cls += [i]*ni; rep.add(base)
    base=len(cls); ex=list(range(base,32))
    E=[[-1]*32 for _ in range(32)]; bits=[]
    def put(i,j,v):
        E[i][j]=E[j][i]=v
    for i,j in combinations(ex,2):
        if a[i-base]<0 or a[i-base]!=a[j-base]:
            v=c.var(); bits.append(v); put(i,j,v)
    for i,k in enumerate(cls):
        for j,t in zip(ex,a):
            if i in rep:v=1 if t==k else -1
            elif t>=0 and (t-k)%5 in (1,4):v=-1
            else:v=c.var();bits.append(v)
            put(i,j,v)
    for i,j in combinations(range(base),2):
        if (cls[i]-cls[j])%5 in (1,4):
            put(i,j,c.var() if any(E[i][k]!=-1 and E[j][k]!=-1 for k in ex) else 1)
    for i,j,k in combinations(range(32),3):c.add(-E[i][j],-E[i][k],-E[j][k])
    for i,j in combinations(range(32),2):
        if E[i][j]!=1 and not any(x==y==1 for x,y in zip(E[i],E[j])):
            c.add(E[i][j],*(c.both(x,y) for x,y in zip(E[i],E[j])))
    for gg in g:
        for i,j in zip(gg[1:],gg[2:]):c.lex(E[i][base:],E[j][base:])
    # Two-sided lex sorting is safe: minimize the normal-by-exception
    # incidence matrix in row-major order under the two permutation groups.
    for i,j in zip(ex,ex[1:]):
        if a[i-base]==a[j-base]:c.lex(E[i][:base],E[j][:base])
    caps=[d[k] for k in cls]+list(b)
    caps=[min(k,32-row.count(-1)) for k,row in zip(caps,E)]
    budget=sum(caps)-380
    if budget<0:
        c.add();return c,E,bits
    hi=[(-1 if k<13 else 1 if i in rep else c.var()) for i,k in enumerate(caps)]
    c.atmost(hi,13)
    for i,j in combinations(range(32),2):c.add(-hi[i],-hi[j],-E[i][j])
    slack=[]
    for i,(k,row) in enumerate(zip(caps,E)):
        c.atmost(row+([-hi[i]] if k==13 else []),k)
        vs=[v for v in row if abs(v)>1]
        skip=row.count(1)+len(vs)-k
        assert skip>=0
        if skip<len(vs):
            ub=min(len(vs)-1,skip+budget)
            with ITotalizer(lits=[-v for v in vs],ubound=ub,top_id=c.top) as tot:
                c.top=max(c.top,tot.top_id); c.cl+=tot.cnf.clauses
                slack+=tot.rhs[skip:]
                if skip+budget<len(tot.rhs):c.add(-tot.rhs[skip+budget])
    c.atmost(slack,budget)
    return c,E,bits

def ind14(B):
    def f(M,ch):
        if len(ch)==14:return ch
        while M.bit_count()+len(ch)>=14:
            v=M&-M; M-=v; i=v.bit_length()-1
            ans=f(M&~B[i],ch+[i])
            if ans is not None:return ans
        return None
    return f(2**32-1,[])

def weighted(B):
    rows=list(dict.fromkeys(B)); rep=[B.index(r) for r in rows]
    G=nx.Graph()
    for i,r in enumerate(rows):G.add_node(i,w=B.count(r))
    for i,j in combinations(range(len(rows)),2):
        if B[rep[i]]>>rep[j]&1:G.add_edge(i,j)
    return G

def scan():
    status=Counter(); models=Counter(); seen=defaultdict(list); total=0
    for d,n,a,b in P:
        S=sum(d)
        if S<60 or monotonic()-start>235:break
        c,E,bits=build(d,n,a,b)
        with Solver(name='cadical195',bootstrap_with=c.cl) as sol:
            count=0
            while True:
                if monotonic()-start>245 or count>=1000:
                    state="paused";break
                sol.conf_budget(30000)
                sat=sol.solve_limited()
                if sat is not True:
                    state="exhausted" if sat is False else "conflict cutoff";break
                m=set(sol.get_model());count+=1
                B=tuple(sum(1<<j for j in range(32) if v in m) for row in E for v0 in [0]
                        for _ in [None] for j0 in [0] for row0 in [row]
                        for dummy in [None] for E_unused in [None]
                        for v_unused in [None] for tmp in [None]) if False else tuple(
                            sum(1<<j for j,v in enumerate(row) if v in m) for row in E)
                deg=tuple(x.bit_count() for x in B)
                assert max(deg)==13 and sum(deg)>=380
                assert all((not (B[i]&B[j]) and min(deg[i],deg[j])<13)
                           if B[i]>>j&1 else B[i]&B[j] for i,j in combinations(range(32),2))
                I=ind14(B)
                if I is not None:
                    sol.add_clause([E[i][j] for i,j in combinations(I,2)])
                    continue
                models[S]+=1
                G=weighted(B)
                key=tuple(sorted((G.nodes[i]['w'],G.degree(i)) for i in G))
                if not any(nx.is_isomorphic(G,H,node_match=lambda x,y:x['w']==y['w']) for H in seen[key]):
                    seen[key].append(G);total+=1
                    if total<=30:
                        print("unordered graph",total,"anchor sum",S,"blue edges",sum(deg)//2,
                              nx.to_graph6_bytes(G,header=False).strip().decode(),
                              [G.nodes[i]['w'] for i in G],flush=True)
                sol.add_clause([-v if v in m else v for v in bits])
        status[S,state]+=1
    print("seven-case processed statuses",sorted(status.items(),reverse=True),
          "valid models",sorted(models.items(),reverse=True),
          "distinct unordered graphs",total,"unstarted skeletons",len(P)-sum(status.values()),
          "elapsed",round(monotonic()-start,1),flush=True)
scan()
```
