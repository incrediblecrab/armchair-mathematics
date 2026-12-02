```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

X, Y = range(7), range(7,14)
paths = [(0,7,1,8,2), (9,3,10,4), (11,5,12), (6,13)]
H = sorted((max(a,b),min(a,b)) for p in paths for a,b in zip(p,p[1:]))
edges = sorted(set(H) | {(u,v) for u in range(14) for v in range(14)
                         if u!=v and (u<7 or v>=7)})
pool = IDPool()
var = {e:pool.id(e) for e in edges}
cnf = [[var[e]] for e in H]
for u in range(14):
    out = [var[e] for e in edges if e[0]==u]
    inc = [var[e] for e in edges if e[1]==u]
    for vs,b in [(out,3+(u>=7)),(inc,3+(u<7))]:
        cnf.extend(CardEnc.equals(vs,b,vpool=pool,encoding=EncType.seqcounter).clauses)
    match = [var[a,b] for a,b in edges if a<7<=b and (a==u or b==u)]
    cnf.extend(CardEnc.atmost(match,1,vpool=pool,encoding=EncType.pairwise).clauses)
degree = Solver(name='g4', bootstrap_with=cnf)
conn = Solver(name='g4', bootstrap_with=cnf)

def bits(z):
    while z:
        a=z&-z
        yield a.bit_length()-1
        z^=a

def reach(rows, source, live):
    seen=todo=source
    while todo:
        a=todo&-todo
        todo^=a
        new=rows[a.bit_length()-1]&live&~seen
        todo|=new
        seen|=new
    return seen

def board(n):
    return [sum(1<<j for j in c) for k in (0,1,2) for c in combinations(range(n),k)]

B14,B28=board(14),board(28)
assert (len(B14),len(B28))==(106,407)
def failed_cut(rows, tests):
    n=len(rows)
    full=(1<<n)-1
    rev=[0]*n
    for u,r in enumerate(rows):
        for v in bits(r):
            rev[v]|=1<<u
    for S in tests:
        live=full^S
        root=live&-live
        F=reach(rows,root,live)
        if F!=live:
            return F,live^F
        R=reach(rev,root,live)
        if R!=live:
            return live^R,R
    return None

learned=[]
def strong_model(a):
    while conn.solve(assumptions=a):
        model=set(conn.get_model())
        rows=tuple(sum(1<<v for v in range(14) if var.get((u,v),0) in model)
                   for u in range(14))
        fail=failed_cut(rows,B14)
        if not fail:
            return rows
        L,R=fail
        clause=[var[u,v] for u in bits(L) for v in bits(R) if (u,v) in var]
        conn.add_clause(clause)
        learned.append((L,R))
    return None

# All possible pure-side witnesses, both orientations. No matching or
# interior is fixed in the SAT instance; both cuts use the same adjacency.
cuts=[]
for offset in (0,7):
    for T in range(1,128):
        pure=T<<offset
        for st in combinations(bits(16383^pure),2):
            S=sum(1<<s for s in st)
            other=16383^pure^S
            L,R=(pure,other) if offset else (other,pure)
            cross=[(u,v) for u,v in edges if L>>u&1 and R>>v&1]
            hs=[e for e in cross if e in H]
            if len(hs)!=1:
                continue
            e=hs[0]
            a=[-var[f] for f in cross if f!=e]
            if degree.solve(assumptions=a):
                cuts.append((e,L,S,a))
print("degree-feasible pure-side witnesses:", sorted(Counter(e for e,*_ in cuts).items()))
pair_total=pair_deg=pair_strong=0
for (e,L,S,a),(f,LL,SS,b) in combinations(cuts,2):
    if e==f:
        continue
    pair_total+=1
    if not degree.solve(assumptions=a+b):
        continue
    pair_deg+=1
    pair_strong+=strong_model(a+b) is not None
print("distinct-arc cut pairs / degree-feasible / strong:",pair_total,pair_deg,pair_strong)
print("distinct connectivity clauses needed for pair test:",len(set(learned)))

def lift(rows,t):
    return tuple(sum(1<<(v+14*(s^((u,v) in t))) for v in bits(rows[u]))
                 for s in (0,1) for u in range(14))

def sep(rows,u,v):
    q=list(rows)
    assert q[u]>>v&1
    q[u]^=1<<v
    for S in B28:
        if not (S&((1<<u)|(1<<v))) and not (reach(q,1<<u,((1<<28)-1)^S)>>v&1):
            return tuple(bits(S))
    return None

stat=Counter()
seeds=set()
winner=None
for e,L,S,a in cuts:
    rows=strong_model(a)
    if rows is None or rows in seeds:
        continue
    seeds.add(rows)
    M=[(u,v) for u in X for v in bits(rows[u]) if v>=7]
    assert len(M)==3
    for pair in combinations(M,2):
        for h in H:
            t=tuple(sorted((*pair,h)))
            A=lift(rows,t)
            assert failed_cut(A,B28) is None
            crit=[(u,w,s) for u,v in H for w in [v+14*((u,v) in t)]
                  for s in [sep(A,u,w)] if s is not None]
            stat[len(crit)]+=1
            if winner is None or len(crit)>len(winner[-1]):
                winner=(rows,t,crit)
print("targeted strong completions:",len(seeds),"exact upstairs histogram:",sorted(stat.items()))
print("best (base rows, crossed base arcs, critical representative with upstairs separator):",winner)
degree.delete()
conn.delete()
```
