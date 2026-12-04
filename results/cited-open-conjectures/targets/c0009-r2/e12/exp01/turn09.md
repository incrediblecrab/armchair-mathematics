```python
from itertools import product, combinations
from collections import Counter, defaultdict
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Solver

# Exhaust the dense end of the seven-vertex remainder first. If e>=m,
# the TOTAL shortfall of low vertices below degree 12 is
#     384 + k - 2e <= 397 - 2m.
# Thus every pentagon through a (13,12) anchor has degree sum >=
# 61-(397-2m). In particular the 198-edge stratum needs only sums 60..62.
# A pentagon exists: any t in T has a neighbor on each side by saturation.
start = monotonic()
def skeletons(m):
    D = 397-2*m
    for n0,n1 in product(range(1,12),range(1,13)):
        for n2,n3,n4 in product(range(1,13-n0),range(1,8),range(1,14-n1)):
            n=(n0,n1,n2,n3,n4)
            if any(n[i]+n[(i+2)%5]>13 for i in range(5)): continue
            s0,s1=13-n1-n4,12-n0-n2
            for z in range(8-n3):
                # sum d(C)=64-h-z, where h is the number of exceptions.
                if 64-(32-sum(n))-z<61-D: continue
                q=7-n3-z
                for s2 in range(q+1):
                    for s3 in range(q-s2+1):
                        s=(s0,s1,s2,s3,q-s2-s3)
                        d=tuple(s[i]+n[(i-1)%5]+n[(i+1)%5] for i in range(5))
                        if max(d)>13 or any(d[i]==d[(i+1)%5]==13 for i in range(5)): continue
                        if any((tuple(d[(i+u*j)%5] for j in range(5)),
                                tuple(n[(i+u*j)%5] for j in range(5)))<(d,n)
                               for i in range(5) for u in (-1,1)
                               if d[i]==13 and d[(i+u)%5]==12): continue
                        a=(-1,)*z+tuple(i for i in range(5) for _ in range(s[i]))
                        bound=[]
                        for t in a:
                            p=sum(n[i]-1 for i in range(5) if t<0 or (i-t)%5 not in (1,4))
                            p+=(t>=0)+len(a)-(s[t] if t>=0 else 1)
                            bound.append(min(p,12 if t>=0 and d[t]==13 else 13))
                        caps=[d[i] for i in range(5) for _ in range(n[i])]+bound
                        if sum(caps)-max(0,caps.count(13)-13)<2*m: continue
                        yield d,n,a,tuple(bound)

class Formula:
    def __init__(self):
        self.cl=[[1]]; self.top=1; self.cache={}
    def var(self):
        self.top+=1
        return self.top
    def add(self,*l):
        q=set(l)
        if 1 not in q and not any(-v in q for v in q):self.cl.append(sorted(q-{-1}))
    def both(self,x,y):
        if x==-1 or y==-1 or x==-y:return -1
        if x==1 or x==y:return y
        if y==1:return x
        k=tuple(sorted((x,y)))
        if k not in self.cache:
            v=self.var();self.cache[k]=v
            self.add(-v,x);self.add(-v,y);self.add(v,-x,-y)
        return self.cache[k]
    def atmost(self,l,k):
        k-=l.count(1); l=[v for v in l if abs(v)>1]
        if k<0:self.add()
        elif k==0:
            for v in l:self.add(-v)
        elif k<len(l):
            enc=CardEnc.atmost(l,k,top_id=self.top,encoding=EncType.seqcounter)
            self.top=max(self.top,enc.nv);self.cl.extend(enc.clauses)
    def lex(self,A,B):
        p=1
        for x,y in zip(A,B):
            if x==y:continue
            self.add(-p,-x,y)
            p=self.both(self.both(p,-self.both(x,-y)),-self.both(-x,y))

def build(sk,m):
    d,n,a,b=sk;c=Formula()
    E=[[-1]*32 for _ in range(32)]; cls=[]; gr=[]; rep=set(); bits=[]
    def edge(x,y,v):E[x][y]=E[y][x]=v
    for i,ni in enumerate(n):
        base=len(cls); gr.append(list(range(base,base+ni)));rep.add(base);cls += [i]*ni
    base=len(cls);ex=range(base,32)
    assert base+len(a)==32 and d[:2]==(13,12)
    for x,y in combinations(ex,2):
        if a[x-base]<0 or a[x-base]!=a[y-base]:
            v=c.var();bits.append(v);edge(x,y,v)
    for x,k in enumerate(cls):
        for y,t in zip(ex,a):
            if x in rep:v=1 if t==k else -1
            elif t>=0 and (t-k)%5 in (1,4):v=-1
            else:v=c.var();bits.append(v)
            edge(x,y,v)
    # Adjacent normal classes have no common normal neighbor. So all their
    # pair colors are functions of their two exception-neighborhood types.
    for x,y in combinations(range(base),2):
        if (cls[x]-cls[y])%5 not in (1,4):continue
        common=[c.both(E[x][j],E[y][j]) for j in ex]
        common=[v for v in common if v!=-1]
        if not common:edge(x,y,1);continue
        if 1 in common:continue
        v=c.var();edge(x,y,v)
        c.add(v,*common)
        for t in common:c.add(-t,-v)
    for x,y in combinations(range(32),2):
        if y<base:continue
        for z in range(y+1,32):c.add(-E[x][y],-E[x][z],-E[y][z])
        if E[x][y]!=1 and not any(u==v==1 for u,v in zip(E[x],E[y])):
            c.add(E[x][y],*(c.both(u,v) for u,v in zip(E[x],E[y])))
    # Same-class normal pairs share a cycle neighbor, as do
    # nonconsecutive distinct normal classes. They need no saturation clause.
    for g in gr:
        for i,j in zip(g[1:],g[2:]):c.lex(E[i][base:],E[j][base:])
    for i in range(base,31):
        if a[i-base]==a[i+1-base]:c.lex(E[i][:base],E[i+1][:base])
    caps=[min(k,32-row.count(-1)) for k,row in zip([d[k] for k in cls]+list(b),E)]
    budget=sum(caps)-2*m
    if budget<0:c.add();return c,E,bits
    hi=[-1 if k<13 else 1 if i in rep else c.var() for i,k in enumerate(caps)]
    c.atmost(hi,13)
    for i,j in combinations(range(32),2):c.add(-hi[i],-hi[j],-E[i][j])
    slack=[]
    for i,(k,row) in enumerate(zip(caps,E)):
        c.atmost(row+([-hi[i]] if k==13 else []),k)
        vs=[v for v in row if abs(v)>1]
        skip=row.count(1)+len(vs)-k
        if skip<len(vs):
            with ITotalizer(lits=[-v for v in vs],ubound=min(len(vs)-1,skip+budget),
                            top_id=c.top) as t:
                c.top=max(c.top,t.top_id);c.cl.extend(t.cnf.clauses)
                slack.extend(t.rhs[skip:])
                if skip+budget<len(t.rhs):c.add(-t.rhs[skip+budget])
    c.atmost(slack,budget)
    return c,E,bits

def independent14(B):
    def rec(s,k,mask):
        if k==0:return mask
        while s.bit_count()>=k:
            v=s&-s;s-=v
            ans=rec(s&~B[v.bit_length()-1],k-1,mask|v)
            if ans:return ans
        return 0
    return rec(2**32-1,14,0)

def quotient(B):
    rows=list(dict.fromkeys(B)); reps=[B.index(r) for r in rows]
    G=nx.Graph()
    for i,r in enumerate(rows):G.add_node(i,w=B.count(r))
    for i,j in combinations(range(len(rows)),2):
        if B[reps[i]]>>reps[j]&1:G.add_edge(i,j)
    return G

def scan():
    seen=defaultdict(list); byedges=Counter()
    for m in (198,197,196,195):
        P=sorted(skeletons(m),key=lambda p:(-sum(p[0]),p))
        print("seven-case e >=",m,"eligible pentagon skeletons by sum",
              sorted(Counter(sum(d) for d,n,a,b in P).items(),reverse=True),flush=True)
        status=Counter(); models=Counter()
        for ix,sk in enumerate(P):
            if monotonic()-start>=245:break
            c,E,bits=build(sk,m)
            with Solver(name='cadical195',bootstrap_with=c.cl) as sol:
                while monotonic()-start<246:
                    sol.conf_budget(180000)
                    sat=sol.solve_limited()
                    if sat is not True:
                        status["exhausted" if sat is False else "conflict cutoff"]+=1
                        break
                    truth=set(sol.get_model())
                    B=tuple(sum(1<<j for j,v in enumerate(row) if v in truth) for row in E)
                    deg=[r.bit_count() for r in B]; e=sum(deg)//2
                    assert e>=m and max(deg)==13 and all(
                        not(B[i]&B[j]) and min(deg[i],deg[j])<13 if B[i]>>j&1 else B[i]&B[j]
                        for i,j in combinations(range(32),2))
                    I=independent14(B)
                    if I:
                        sol.add_clause([E[x][y] for x,y in combinations(
                            [j for j in range(32) if I>>j&1],2)])
                        continue
                    models[e]+=1
                    G=quotient(B)
                    key=e,tuple(sorted((G.nodes[i]['w'],G.degree(i)) for i in G))
                    if not any(nx.is_isomorphic(G,H,node_match=lambda a,b:a['w']==b['w'])
                               for H in seen[key]):
                        seen[key].append(G);byedges[e]+=1
                        if byedges[e]<=20:
                            print("e",e,"graph",byedges[e],nx.to_graph6_bytes(
                                G,header=False).strip().decode(),[G.nodes[i]['w'] for i in G],flush=True)
                    sol.add_clause([-v if v in truth else v for v in bits])
                else:status["wall cutoff"]+=1
        complete=status["exhausted"]==len(P)
        print("threshold",m,"STRUCTURALLY EXHAUSTED" if complete else "PARTIAL",
              "statuses",dict(status),"unstarted",len(P)-sum(status.values()),
              "valid models",dict(models),"distinct graphs to date",dict(byedges),
              "elapsed",round(monotonic()-start,1),flush=True)
        if not complete or monotonic()-start>=237:break
scan()
```
