```python
from pathlib import Path
src = r'''
from n60_flow3 import profiles60, flow
from itertools import combinations
from collections import defaultdict, Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def witness(p, counts):
    K=[k for k,m in enumerate(p,1) for _ in range(m)]
    B=[]; start=0
    for k in K:
        B.append(((1<<k)-1)<<start); start+=k
    def sub(b):
        s=b
        while s:
            yield s
            s=(s-1)&b
        yield 0
    S=[list(sub(b)) for b in B]
    shifts=[(d,i) for d,b in enumerate(B) if K[d]>1 for i in S[d] if i.bit_count()==1]
    shapes=defaultdict(list)
    for k,L,m in counts: shapes[k].extend([L]*m)
    L1={q:shapes[K[q[0]]].pop() for q in shifts}
    loss=defaultdict(set)
    for l in range(1,6):
        G=nx.DiGraph()
        for e in range(26):
            if K[e]==l: G.add_edge(e,'t',capacity=5-l)
        need=0
        for q,L in L1.items():
            n=L[l-1]
            if not n: continue
            G.add_edge('s',q,capacity=n); need+=n
            for e in range(26):
                if K[e]==l and q[0]!=e: G.add_edge(q,e,capacity=1)
        if need:
            val,F=nx.maximum_flow(G,'s','t')
            if val!=need: return 'flow assignment failed',l,val,need
            for q in shifts:
                for e,v in F.get(q,{}).items():
                    if v: loss[q].add(e)

    # Every shift by >=2 donor bits loses singleton 0 and |U| pair targets.
    # Thus even allocating each moved bit to a different lost target cannot
    # repair all of them. At true pair endpoints reserve two internal edges.
    for d,b in enumerate(B):
        if K[d]<3: continue
        pairs=[e for e in range(26) if K[e]==2]
        pool=IDPool()
        with Solver(name='cadical195') as sat:
            def atmost(xs,n):
                if len(xs)>n:
                    sat.append_formula(CardEnc.atmost(xs,n,vpool=pool,encoding=EncType.seqcounter).clauses)
            v={(s,e):pool.id() for s in S[d] for e in pairs}
            for s in S[d]:
                if s in (0,b) or s.bit_count()==1:
                    for e in pairs: sat.add_clause([v[s,e] if e in loss[d,s] else -v[s,e]])
                else:
                    xs=[v[s,e] for e in pairs]; k=s.bit_count()
                    atmost(xs,k); atmost([-x for x in xs],len(xs)-k)
            for e in pairs:
                for s in S[d]:
                    ns=[v[s^i,e] for i in S[d] if i.bit_count()==1]
                    # If not lost, at most three adjacent masks may lose E.
                    for z in combinations(ns,4): sat.add_clause([v[s,e]]+[-x for x in z])
            if not sat.solve(): return 'higher shift design failed',d
            model=set(sat.get_model())
            for s in S[d]:
                if s!=b and s.bit_count()>=2:
                    loss[d,s].add(0)
                    loss[d,s].update(e for e in pairs if v[s,e] in model)

    F={}
    for d,e in combinations(range(26),2):
        for u in S[d]:
            for v in S[e]:
                if not u or not v: val=(u|v) in (B[d],B[e])
                elif u==B[d] and v==B[e]: val=True
                elif v==B[e]: val=e not in loss[d,u]
                elif u==B[d]: val=d not in loss[e,v]
                else: val=False
                x=u|v
                if x in F: assert F[x]==val
                F[x]=val
    degree=Counter()
    for x,col in F.items():
        w=x
        while w:
            i=w&-w; w-=i
            if F[x^i]!=col:
                degree[x]+=1; degree[x^i]+=1
    assert max(degree.values())<=5, (p,degree.most_common(3))
    for d,b in enumerate(B):
        for u in S[d]:
            if u in (0,b): continue
            lost={e for e in range(26) if e!=d and not any(F[u|v] for v in S[e])}
            assert lost==loss[d,u] and lost
            if len(lost)==1:
                assert K[next(iter(lost))]<=K[d]-u.bit_count()
                assert not any(F[u|v] for e in range(26) if e!=d for v in S[e] if v!=B[e])
            if u.bit_count()>=2: assert len(lost)>u.bit_count()
    return 'verified',len(F),max(degree.values()),sum(len(loss[q]) for q in shifts)
'''
Path('n60_design4.py').write_text(src)
exec(src)
for p in profiles60():
    st,c=flow(p)
    if st==0: print(p,witness(p,c),flush=True)
```
