```python
from collections import Counter, defaultdict
from itertools import combinations, product
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Solver

# Seven-vertex remainder, e=194 next. Strengthen the pentagon-sum bound.
# Write A=N(u), B=N(v), of sizes 13,12, and T of size 7. There are at
# least THREE internally disjoint pentagons through uv. Indeed, a cut
# killing all A--T--B paths, deleting a,b,t vertices in those layers,
# requires 7 <= t+a*a+b*(b+1): uncovered T vertices with all A contacts
# deleted are covered by a independent neighborhoods, each of size <=a
# on that set (otherwise extend A minus the deleted vertices to 14).
# The corresponding bound on the B side is b*(b+1). No cut of size <=2
# works. The paths use neither endpoint internally. For independent I in
# T, Hall also matches I into A and all but one of I into B, hence gives
# at least |I|-1 disjoint paths. Each path consumes at least 61-S units
# of low-degree shortfall if S is the maximum anchored pentagon degree sum.
start = monotonic()
assert max(t+a*a+b*(b+1) for a,b,t in product(range(3),repeat=3)
           if a+b+t<=2)==6

def skeletons(m):
    for n0,n1 in product(range(1,12),range(1,13)):
        for n2,n3,n4 in product(range(1,13-n0),range(1,8),range(1,14-n1)):
            n=(n0,n1,n2,n3,n4)
            if any(n[i]+n[(i+2)%5]>13 for i in range(5)): continue
            h=32-sum(n)
            for z in range(8-n3):
                S=64-h-z
                if 3*(61-S)>397-2*m: continue
                q=7-n3-z
                for s2 in range(q+1):
                    for s3 in range(q-s2+1):
                        s=(13-n1-n4,12-n0-n2,s2,s3,q-s2-s3)
                        d=tuple(s[i]+n[(i-1)%5]+n[(i+1)%5] for i in range(5))
                        if max(d)>13 or any(d[i]==d[(i+1)%5]==13 for i in range(5)): continue
                        if any((tuple(d[(i+u*j)%5] for j in range(5)),
                                tuple(n[(i+u*j)%5] for j in range(5)))<(d,n)
                               for i in range(5) for u in (-1,1)
                               if d[i]==13 and d[(i+u)%5]==12): continue
                        a=(-1,)*z+tuple(i for i in range(5) for _ in range(s[i]))
                        assert len(a)==h and sum(d)==S
                        b=[]
                        for t in a:
                            p=sum(n[i]-1 for i in range(5) if t<0 or (i-t)%5 not in (1,4))
                            p+=(t>=0)+h-(s[t] if t>=0 else 1)
                            b.append(min(p,12 if t>=0 and d[t]==13 else 13))
                        caps=[d[i] for i in range(5) for _ in range(n[i])]+b
                        kmax=min(13,caps.count(13))
                        if sum(caps)-caps.count(13)+kmax<2*m: continue
                        # All class-3 normals, together with all exceptions
                        # contacting representative 2 (or 4), are independent.
                        paths=max(3,n3+max(s[2],s[4])-1)
                        if paths*(61-S)>384+kmax-2*m: continue
                        yield d,n,a,tuple(b)

class Formula:
    def __init__(self):
        self.cl=[[1]]; self.top=1; self.cache={}
    def var(self):
        self.top+=1
        return self.top
    def add(self,*l):
        if 1 in l:return
        q=set(l);q.discard(-1)
        if not any(-v in q for v in q):self.cl.append(sorted(q))
    def both(self,x,y):
        if x==-1 or y==-1 or x==-y:return -1
        if x==1 or x==y:return y
        if y==1:return x
        k=(x,y) if x<y else (y,x)
        if k not in self.cache:
            v=self.var();self.cache[k]=v
            self.cl.extend(([-v,x],[-v,y],[v,-x,-y]))
        return self.cache[k]
    def atmost(self,l,k):
        k-=l.count(1); l=[v for v in l if abs(v)>1]
        if k<0:self.cl.append([])
        elif k==0:self.cl.extend([-v] for v in l)
        elif k<len(l):
            enc=CardEnc.atmost(l,k,top_id=self.top,encoding=EncType.seqcounter)
            self.top=max(self.top,enc.nv);self.cl.extend(enc.clauses)
    def lex(self,A,B):
        p=1
        for x,y in zip(A,B):
            if x!=y:
                self.add(-p,-x,y)
                p=self.both(self.both(p,-self.both(x,-y)),-self.both(-x,y))

def build(sk,m):
    d,n,a,b=sk;c=Formula()
    E=[[-1]*32 for _ in range(32)]; cls=[]; gr=[]; rep=set(); bits=[]
    def edge(x,y,v):E[x][y]=E[y][x]=v
    for i,ni in enumerate(n):
        k=len(cls);gr.append(list(range(k,k+ni)));rep.add(k);cls += [i]*ni
    base=len(cls);ex=range(base,32)
    for x,y in combinations(ex,2):
        if a[x-base]<0 or a[x-base]!=a[y-base]:
            v=c.var();bits.append(v);edge(x,y,v)
    for x,k in enumerate(cls):
        for y,t in zip(ex,a):
            if x in rep:v=1 if t==k else -1
            elif t>=0 and (t-k)%5 in (1,4):v=-1
            else:v=c.var();bits.append(v)
            edge(x,y,v)
    for k in range(5):
        for x in gr[k]:
            for y in gr[(k+1)%5]:
                common=[c.both(E[x][j],E[y][j]) for j in ex
                        if E[x][j]!=-1 and E[y][j]!=-1]
                if not common:edge(x,y,1);continue
                if 1 in common:continue
                v=c.var();edge(x,y,v);c.add(v,*common)
                for t in common:c.add(-t,-v)
    for y in ex:
        for x in range(y):
            for z in range(y+1,32):c.add(-E[x][y],-E[x][z],-E[y][z])
            if E[x][y]!=1 and not any(u==v==1 for u,v in zip(E[x],E[y])):
                c.add(E[x][y],*(c.both(u,v) for u,v in zip(E[x],E[y]) if u!=-1 and v!=-1))
    for g in gr:
        for i,j in zip(g[1:],g[2:]):c.lex(E[i][base:],E[j][base:])
    for i in range(base,31):
        if a[i-base]==a[i+1-base]:c.lex(E[i][:base],E[i+1][:base])
    # Cheap red-clique clauses before the lazy general independent-set test.
    for i in range(5):
        g=gr[i]+gr[(i+2)%5]
        if len(g)==13:
            for x in ex:c.add(*(E[x][y] for y in g))
    caps=[min(k,32-row.count(-1)) for k,row in zip([d[k] for k in cls]+list(b),E)]
    budget=sum(caps)-2*m
    if budget<0:c.add();return c,E,bits
    hi=[-1 if k<13 else 1 if i in rep else c.var() for i,k in enumerate(caps)]
    c.atmost(hi,13)
    for i,j in combinations(range(32),2):
        if hi[i]!=-1 and hi[j]!=-1 and E[i][j]!=-1:c.add(-hi[i],-hi[j],-E[i][j])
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
    def rec(s,k,w):
        if not k:return w
        while s.bit_count()>=k:
            v=s&-s;s-=v
            ans=rec(s&~B[v.bit_length()-1],k-1,w|v)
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

def invariant(G):
    # Refine the weighted quotient before doing any graph-isomorphism calls.
    colors={v:(G.nodes[v]['w'],G.degree(v)) for v in G}
    signatures=[]
    for _ in range(3):
        part={v:(colors[v],tuple(sorted(colors[u] for u in G[v]))) for v in G}
        signatures.append(tuple(sorted(Counter(part.values()).items())))
        ids={s:i for i,s in enumerate(sorted(set(part.values())))}
        colors={v:ids[s] for v,s in part.items()}
    return tuple(signatures)

for threshold in (194,193):
    P=sorted(skeletons(threshold),key=lambda p:(-sum(p[0]),p))
    print("seven-case e >=",threshold,"skeletons after disjoint-pentagon bound",
          sorted(Counter(sum(d) for d,n,a,b in P).items(),reverse=True),flush=True)
    seen=defaultdict(list); byedges=Counter(); models=Counter(); status=Counter()
    for ix,sk in enumerate(P):
        if monotonic()-start>=252:break
        S=sum(sk[0])
        c,E,bits=build(sk,threshold)
        with Solver(name='cadical195',bootstrap_with=c.cl) as sol:
            while monotonic()-start<253:
                sol.conf_budget(90000)
                sat=sol.solve_limited()
                if sat is not True:
                    status[S,"exhausted" if sat is False else "conflict cutoff"]+=1
                    break
                truth=set(sol.get_model())
                B=tuple(sum(1<<j for j,v in enumerate(row) if v in truth) for row in E)
                deg=[r.bit_count() for r in B];e=sum(deg)//2
                assert e>=threshold and max(deg)==13 and all(
                    (not(B[i]&B[j]) and min(deg[i],deg[j])<13) if B[i]>>j&1 else B[i]&B[j]
                    for i,j in combinations(range(32),2))
                I=independent14(B)
                if I:
                    sol.add_clause([E[x][y] for x,y in combinations(
                        [j for j in range(32) if I>>j&1],2)])
                    continue
                models[e]+=1
                G=quotient(B);key=e,invariant(G)
                if not any(nx.is_isomorphic(G,H,node_match=lambda a,b:a['w']==b['w'])
                           for H in seen[key]):
                    seen[key].append(G);byedges[e]+=1
                    if e==threshold and byedges[e]<=12:
                        print("unordered",e,byedges[e],nx.to_graph6_bytes(
                            G,header=False).strip().decode(),[G.nodes[i]['w'] for i in G],flush=True)
                sol.add_clause([-v if v in truth else v for v in bits])
            else:status[S,"wall cutoff"]+=1
    complete=sum(v for (s,k),v in status.items() if k=="exhausted")==len(P)
    print("threshold",threshold,"STRUCTURALLY EXHAUSTED" if complete else "PARTIAL",
          "statuses",sorted(status.items(),reverse=True),"unstarted",len(P)-sum(status.values()),
          "valid models",dict(models),"distinct graphs",dict(byedges),
          "elapsed",round(monotonic()-start,1),flush=True)
    if not complete or monotonic()-start>235:break
```
