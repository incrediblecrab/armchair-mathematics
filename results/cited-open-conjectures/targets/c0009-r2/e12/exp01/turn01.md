```python
from itertools import combinations, permutations, combinations_with_replacement, product
from collections import Counter, defaultdict
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType, ITotalizer

# Eight-vertex remainder: at most four vertices have degree below 12.
# The degree-12 vertices induce a nonbipartite graph (at least 28 vertices,
# independence number <=13). On a shortest odd cycle of length r>=7 in
# that graph, another degree-12 vertex sees at most two cycle vertices;
# each of f<=4 low vertices sees at most floor(r/2). Thus
# 12*r <= 2*(32-f)+f*(r//2), impossible for r>=7.
# Choose an all-degree-12 pentagon. Each vertex sees 0, 1 or 2 of it,
# with total deficiency from 2 equal to 64-5*12=4.
start = monotonic()
D5 = [tuple((a+s*i)%5 for i in range(5)) for a in range(5) for s in (-1,1)]

def profiles():
    out = {}
    for z in range(3):
        h = 4-z
        pairs = list(combinations(range(h),2))
        for single in combinations_with_replacement(range(5), 4-2*z):
            att = (-1,)*z + single
            for edge in range(1<<len(pairs)):
                F = {ij for k,ij in enumerate(pairs) if edge>>k&1}
                if any(att[i]>=0 and att[i]==att[j] for i,j in F):
                    continue
                if any({(i,j),(i,k),(j,k)}<=F for i,j,k in combinations(range(h),3)):
                    continue
                def key(d,p):
                    a = tuple(-1 if att[i]<0 else d[att[i]] for i in p)
                    e = sum(1<<k for k,(i,j) in enumerate(pairs)
                            if tuple(sorted((p[i],p[j]))) in F)
                    return a,e
                k = min(key(d,p) for d in D5 for p in permutations(range(h)))
                if k in out:
                    continue
                a,e = k
                f = {ij for j,ij in enumerate(pairs) if e>>j&1}
                s = [a.count(i) for i in range(5)]
                # n[i-1]+n[i+1]=12-s[i], counting the pentagon
                # representatives themselves in the five normal classes.
                n = [0]*5
                for i in range(5):
                    n[i] = (12-s[(i-1)%5]+12-s[(i+2)%5]
                            -(12-s[i])+(12-s[(i+1)%5])-(12-s[(i-2)%5]))//2
                if not all(n[(i-1)%5]+n[(i+1)%5]==12-s[i] for i in range(5)):
                    # Solve instead by propagating n[i+2]=12-s[i+1]-n[i].
                    for x in range(1,13):
                        n[0]=x
                        for i in (0,2,4,1):
                            n[(i+2)%5]=12-s[(i+1)%5]-n[i]
                        if all(n[(i-1)%5]+n[(i+1)%5]==12-s[i] for i in range(5)):
                            break
                    else:
                        continue
                if min(n)>0 and sum(n)+h==32:
                    out[k] = (a,f,tuple(n))
    return sorted(out.values(), key=lambda p:(len(p[0]), p[0], sorted(p[1])))

P = profiles()
print("pentagon profile counts by (zero contacts, single contacts):",
      sorted(Counter((a.count(-1),len(a)-a.count(-1)) for a,f,n in P).items()),flush=True)
# Anchor at the consecutive pair covering the most single contacts.
# T consists of one normal class and the uncovered exceptions.
cov = Counter()
for a,f,n in P:
    i = max(range(5),key=lambda i:a.count(i)+a.count((i+1)%5))
    uncovered = len(a)-a.count(i)-a.count((i+1)%5)
    assert uncovered+n[(i+3)%5]==8 and uncovered<=2
    cov[uncovered]+=1
print("eight-case T vertex-cover upper bounds across profiles:",sorted(cov.items()),flush=True)

class CNF:
    def __init__(self):
        self.top=1
        self.cl=[[1]]
        self.cache={}
    def var(self):
        self.top+=1
        return self.top
    def add(self,*lits):
        q=set(lits)
        if 1 in q or any(-x in q for x in q):
            return
        self.cl.append(list(q-{-1}))
    def conj(self,x,y):
        if x==-1 or y==-1 or x==-y: return -1
        if x==1 or x==y: return y
        if y==1: return x
        k=tuple(sorted((x,y)))
        if k not in self.cache:
            v=self.var()
            self.add(-v,x); self.add(-v,y); self.add(v,-x,-y)
            self.cache[k]=v
        return self.cache[k]
    def atmost(self,x,k):
        x=list(x)
        k-=x.count(1)
        x=[v for v in x if abs(v)>1]
        if k<0: self.add()
        elif k==0:
            for v in x:self.add(-v)
        elif k<len(x):
            c=CardEnc.atmost(x,k,top_id=self.top,encoding=EncType.seqcounter)
            self.cl.extend(c.clauses); self.top=max(self.top,c.nv)

def make(a,F,n):
    h=len(a)
    c=CNF()
    groups=[]; cls=[]; rep=set()
    for i,ni in enumerate(n):
        base=len(cls); groups.append(list(range(base,base+ni)))
        cls.extend([i]*ni); rep.add(base)
    base=len(cls); assert base+h==32
    E=[[-1]*32 for _ in range(32)]
    def put(i,j,v):
        E[i][j]=E[j][i]=v
    for x,y in F: put(base+x,base+y,1)
    bits=[]
    for i in range(base):
        k=cls[i]
        for j,t in enumerate(a):
            if i in rep: v=1 if t==k else -1
            elif t in ((k-1)%5,(k+1)%5): v=-1
            else:
                v=c.var(); bits.append(v)
            put(i,base+j,v)
    for i,j in combinations(range(base),2):
        if (cls[i]-cls[j])%5 in (1,4):
            flexible=any(E[i][base+t]!=-1 and E[j][base+t]!=-1 for t in range(h))
            put(i,j,c.var() if flexible else 1)
    # Triangle-freeness and maximality. In particular every cross pair
    # of the two anchor neighborhoods is blue iff its T types are disjoint.
    for i,j,k in combinations(range(32),3):
        c.add(-E[i][j],-E[i][k],-E[j][k])
    for i,j in combinations(range(32),2):
        if E[i][j]==1 or any(E[i][k]==E[j][k]==1 for k in range(32)):
            continue
        c.add(E[i][j],*(c.conj(E[i][k],E[j][k]) for k in range(32) if k not in (i,j)))
    # Sorted masks enumerate multiplicities, not permutations of twins.
    for g in groups:
        for i,j in zip(g[1:],g[2:]):
            for b in range(h):
                for pre in product((1,-1),repeat=b):
                    c.add(-E[i][base+b],E[j][base+b],
                          *(s*E[v][base+k] for k,s in enumerate(pre) for v in (i,j)))
    slack=[]
    for i in range(32):
        row=E[i]
        c.atmost(row,12)
        vs=[v for v in row if abs(v)>1]
        free_misses=row.count(1)+len(vs)-12
        if free_misses<0: slack.extend([1]*(-free_misses))
        if free_misses< len(vs) and vs:
            ub=min(len(vs)-1, max(0,free_misses+4))
            with ITotalizer(lits=[-v for v in vs],ubound=ub,top_id=c.top) as t:
                c.top=max(c.top,t.top_id); c.cl.extend(t.cnf.clauses)
                slack.extend(t.rhs[max(0,free_misses):])
                if 0<=free_misses+4<len(t.rhs): c.add(-t.rhs[free_misses+4])
    c.atmost(slack,4)
    return c,E,bits

def independent14(B):
    def dfs(mask,chosen):
        if len(chosen)==14:return chosen
        while mask.bit_count()+len(chosen)>=14:
            v=mask&-mask; mask-=v; i=v.bit_length()-1
            r=dfs(mask&~B[i],chosen+[i])
            if r is not None:return r
        return None
    return dfs((1<<32)-1,[])

def quotient(B):
    types=list(dict.fromkeys(B))
    reps=[B.index(x) for x in types]
    G=nx.Graph()
    for i,t in enumerate(types):G.add_node(i,w=B.count(t))
    for i,j in combinations(range(len(types)),2):
        if B[reps[i]]>>reps[j]&1:G.add_edge(i,j)
    return G

def scan():
    graphs=defaultdict(list); states=Counter(); models=0
    for no,(a,f,n) in enumerate(P):
        if monotonic()-start>235: break
        c,E,bits=make(a,f,n)
        count=0
        with Solver(name='cadical195',bootstrap_with=c.cl) as solver:
            while True:
                if monotonic()-start>240 or count>=150:
                    status="paused";break
                solver.conf_budget(18000)
                sat=solver.solve_limited()
                if sat is not True:
                    status="exhausted" if sat is False else "conflict cutoff"
                    break
                m=set(solver.get_model()); count+=1
                B=tuple(sum(1<<j for j in range(32) if E[i][j] in m) for i in range(32))
                assert max(b.bit_count() for b in B)==12
                assert sum(b.bit_count() for b in B)>=380
                assert all(not (B[i]&B[j]) if B[i]>>j&1 else B[i]&B[j]
                           for i,j in combinations(range(32),2))
                I=independent14(B)
                if I is not None:
                    solver.add_clause([E[i][j] for i,j in combinations(I,2)])
                    continue
                models+=1
                G=quotient(B)
                k=tuple(sorted((G.nodes[i]['w'],G.degree(i),B[next(j for j in range(32)
                          if B[j]==list(dict.fromkeys(B))[i])].bit_count()) for i in G))
                if not any(nx.is_isomorphic(G,H,node_match=lambda x,y:x['w']==y['w']) for H in graphs[k]):
                    graphs[k].append(G)
                    print("new eight-case unordered graph: quotient graph6, weights, edges:",
                          nx.to_graph6_bytes(G,header=False).strip().decode(),
                          [G.nodes[i]['w'] for i in G],sum(b.bit_count() for b in B)//2,flush=True)
                solver.add_clause([-v if v in m else v for v in bits])
        states[(len(a),status)]+=1
        if no%25==0:print("profile",no,"of",len(P),status,"elapsed",round(monotonic()-start,1),flush=True)
    print("eight-case profile statuses by exceptional count:",sorted(states.items()),
          "valid models",models,"nonisomorphic graphs",sum(map(len,graphs.values())),
          "unstarted",len(P)-sum(states.values()))
    print("seven-case not yet enumerated; no ordering conclusion from this structural pass.")
scan()
```
