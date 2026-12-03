```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from time import monotonic
import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Minisat22

# Direct core-SCC replay on every forest left by the root-slot and
# fixed-neighbor test, BEFORE testing local slots at non-root vertices.
A,B,z=range(6),range(6,13),13
V=range(14)
Z=1<<z
H=Z-1
ALL=2*Z-1

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def code(g,c,labels):
    def rec(i,p):
        return labels[i],tuple(sorted(rec(j,i) for j in g[i] if j!=p))
    return min(rec(i,-1) for i in c)

def forest_types():
    lib=defaultdict(set)
    for j in range(5,11):
        for g in nx.nonisomorphic_trees(j):
            c=nx.center(g)
            col=nx.bipartite.color(g)
            leaves={i for i in g if len(g[i])==1}
            for f in (0,1):
                R={i for i in g if col[i]==f}
                C=set(g)-R
                if len(R)>8 or len(C)>7: continue
                for e in [-1]+sorted(C):
                    if j+(e>=0)+len(leaves-{e})>10: continue
                    if any(len(g[i])>4+(i==e) for i in g): continue
                    for x,y in product([-1]+sorted(R),[-1]+sorted(C)):
                        if x>=0 and y in g[x]: continue
                        labs={i:(int(i in C),int(i==x or i==y),int(i==e)) for i in g}
                        sig=len(R),len(C),int(x>=0),int(y>=0),int(e>=0)
                        lib[sig].add(code(g,c,labs))
    for s in sorted(lib):
        t=tuple(u-v for u,v in zip((8,7,1,1,1),s))
        if t not in lib or t<s: continue
        for g,h in product(sorted(lib[s]),sorted(lib[t])):
            if s!=t or g<=h: yield g,h

@cache
def containers(x,y,u):
    others=sorted(set(V)-{x,y})
    return tuple((1<<x)+sum(1<<j for j in js) for js in combinations(others,u+1))

def decode(f):
    off=[6,0]
    N=[[0]*14 for _ in range(2)]
    D=[[3]*14 for _ in range(2)]
    leaves=[]
    for tree in f:
        group=[]
        def rec(t,p):
            (s,mark,ex),kids=t
            i=z if mark else off[s]
            off[s]+=not mark
            group.append((s,i))
            D[s][i]=4+ex
            if p is not None:
                N[s][i]|=1<<p
                N[1-s][p]|=1<<i
            for k in kids: rec(k,i)
        rec(tree,None)
        L=[(s,i) for s,i in group if N[s][i].bit_count()==1]
        slack=10-sum(D[s][i]-3 for s,i in group)-sum(D[s][i]==4 for s,i in L)
        for s,x in L:
            y=N[s][x].bit_length()-1
            light=(8128,63)[s]
            if not any((K&light&~(1<<x)).bit_count()>=D[s][x]-1 and
                       sum(not(N[s][i]&~K) for i in bits(K^(1<<x)))>=u-1
                       for u in range(3,4+slack) for K in containers(x,y,u)):
                return None
            leaves.append((s,x,y,3+slack))
    return N,D,leaves

def reach(row,seed,live):
    seen=todo=seed&live
    while todo:
        b=todo&-todo
        todo^=b
        add=row[b.bit_length()-1]&live&~seen
        todo|=add
        seen|=add
    return seen

def masks(n):
    return [sum(1<<i for i in s) for k in range(3) for s in combinations(range(n),k)]

core_masks=masks(13)
all_masks=masks(14)

def core_failures(row,col):
    for S in core_masks:
        live=H^S
        if S.bit_count()<=1:  # z deleted: H must survive this deletion
            root=live&-live
            for side,r in enumerate((row,col)):
                X=reach(r,root,live)
                if X!=live:
                    yield (X,live^X) if side==0 else (live^X,X)
        # Reaching from O hits all source SCCs; reversed reaching from I
        # hits all sink SCCs. Failed tests yield valid SAT separation clauses.
        for side,r in enumerate((row,col)):
            X=reach(r,r[z],live)
            if X!=live:
                yield (X|Z,live^X) if side==0 else (live^X,X|Z)

def direct_failure(row,col):
    for S in all_masks:
        live=ALL^S
        root=live&-live
        F=reach(row,root,live)
        if F!=live: return F,S
        F=reach(col,root,live)
        if F!=live: return live^F,S
    return None

def audit(row,col,heavy,stage):
    assert direct_failure(row,col) is None
    critical={}
    for x in V:
        for y in bits(row[x]):
            row[x]^=1<<y
            col[y]^=1<<x
            cut=direct_failure(row,col)
            assert bool(cut)==(next(core_failures(row,col),None) is not None)
            row[x]^=1<<y
            col[y]^=1<<x
            if cut:
                U,S=cut
                W=ALL^U^S
                assert [(i,j) for i in bits(U) for j in bits(row[i]&W)]==[(x,y)]
                critical[x,y]=cut
            else:
                assert (x,y) in heavy
    if stage>=1:
        assert all(e in critical for e in heavy if z in e)
    if len(critical)==50:
        print("HIT rows",row,"heavy cuts",{e:critical[e] for e in heavy},flush=True)
        for S in all_masks:
            live=ALL^S
            root=live&-live
            print("certificate S,root,forward layers,reverse layers",S,root,
                  [layers(r,root,live) for r in (row,col)],flush=True)
    return sum(e in critical for e in heavy),sum(e in critical for e in heavy if z not in e)

def layers(row,root,live):
    seen=front=root
    out=[]
    while front:
        out.append(front)
        nxt=0
        for j in bits(front): nxt|=row[j]
        front=nxt&live&~seen
        seen|=front
    assert seen==live
    return out

def run(N,D,leaves,matched):
    ex=next(i for i in V if D[1][i]==5)
    assert ex in A
    heavy={(x,y) for x in V for y in bits(N[0][x])}
    pool=IDPool()
    G=Minisat22()
    arc={(x,y):pool.id(('arc',x,y)) for x in V for y in V
         if x!=y and (x in A or y in B or (x,y) in heavy)}
    def card(lits,b,equal):
        enc=CardEnc.equals if equal else CardEnc.atmost
        G.append_formula(enc(lits,b,vpool=pool).clauses)
    for e in heavy: G.add_clause([arc[e]])
    for i in V:
        card([v for (x,y),v in arc.items() if x==i],D[0][i],True)
        card([v for (x,y),v in arc.items() if y==i],D[1][i],True)
    card([arc[x,y] for x in A for y in B],2,True)
    for x in A: card([arc[x,y] for y in B],1,False)
    for y in B: card([arc[x,y] for x in A],1,False)
    card([arc[ex,y] for y in B],int(matched),True)

    shores={}
    def witness(e):
        x,y=e
        U,W,T=[[pool.id((e,s,i)) for i in V] for s in range(3)]
        shores[e]=(U,W)
        for i in V:
            G.add_clause([U[i],W[i],T[i]])
            G.add_clause([-U[i],-W[i]])
            G.add_clause([-U[i],-T[i]])
            G.add_clause([-W[i],-T[i]])
        card(T,2,True)
        G.add_clause([U[x]])
        G.add_clause([W[y]])
        for (i,j),v in arc.items():
            if (i,j)!=e: G.add_clause([-U[i],-W[j],-v])
        for i in A:
            for j in B: G.add_clause([-U[i],-W[j]])

    status=[]
    examples=[]
    for stage in range(4):
        if stage==1:
            for e in sorted(heavy):
                if z in e: witness(e)
        if stage==2:
            for e in sorted(heavy):
                if z not in e: witness(e)
        if stage==3:
            for side,x,y,lim in leaves:
                e=(y,x) if side else (x,y)
                card(shores[e][side],lim,False)
        if 'UNSAT' in status:
            status.append('UNSAT')
            continue
        result='budget'
        start=monotonic()
        while monotonic()-start<2.0:
            G.conf_budget(2500)
            ok=G.solve_limited()
            if ok is None: break
            if not ok:
                result='UNSAT'
                break
            model={v for v in G.get_model() if v>0}
            row=[0]*14
            col=[0]*14
            for (x,y),v in arc.items():
                if v in model:
                    row[x]|=1<<y
                    col[y]|=1<<x
            fails=set(core_failures(row,col))
            if not fails:
                examples.append((stage,audit(row,col,heavy,stage)))
                result='SAT'
                break
            for U,W in sorted(fails):
                G.add_clause([arc[i,j] for i in bits(U) for j in bits(W) if (i,j) in arc])
        status.append(result)
    G.delete()
    return tuple(status),examples

forests=[r for f in forest_types() if (r:=decode(f)) is not None]
print("all root-slot survivors:",len(forests),flush=True)
assert len(forests)==12
counts=Counter()
observed=Counter()
for j,(N,D,L) in enumerate(forests):
    for matched in (False,True):
        stat,examples=run(N,D,L,matched)
        counts[matched,stat]+=1
        for stage,val in examples: observed[matched,stage,val]+=1
    print("finished type",j+1,flush=True)
print("matched, (strong core extension, all contacts critical, all heavy critical, plus leaf bounds):")
for key,n in sorted(counts.items()): print(key,n)
print("audited SAT examples: matched,stage,(number critical heavy,number critical old heavy),frequency")
for key,n in sorted(observed.items()): print(key,n)
```
