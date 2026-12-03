```python
from itertools import combinations
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

def edge(a,b):
    return (a,b) if a<b else (b,a)

core=sorted({edge(i,(i+1)%6) for i in range(6)} |
            {edge(i,p) for i in range(6) for p in (6,7)})
mid={e:8+i for i,e in enumerate(core)}
edges={edge(v,mid[e]) for e in core for v in e}
for p in (6,7):
    for i in range(6):
        face=(p,i,(i+1)%6)
        edges.update(combinations(sorted(mid[edge(a,b)] for a,b in combinations(face,2)),2))
E=sorted(edges)
idx={e:i for i,e in enumerate(E)}
G=nx.Graph(E)
assert len(E)==72 and nx.check_planarity(G)[0]
cycles={j:[] for j in (3,4,5)}
def walk(P,I):
    a,b=P[0],P[-1]
    if len(P)>=3 and P[1]<b and G.has_edge(a,b):
        cycles[len(P)].append(I+(idx[edge(a,b)],))
    if len(P)<5:
        for c in G[b]:
            if c>a and c not in P:
                walk(P+(c,),I+(idx[edge(b,c)],))
for a in range(26):
    walk((a,),())
assert len(cycles[3])==48 and len(cycles[5])==168

pairs=[sum(1<<j for j in c) for c in combinations(range(5),2)]
A=np.array([[int(not (a&b)) for b in pairs] for a in pairs],dtype=np.int64)
reach={i:np.linalg.matrix_power(A,i)>0 for i in range(1,6)}
for length_pair,allowed in [((2,5),{1,2}),((4,3),{0,1}),((3,),{0,1})]:
    for i,a in enumerate(pairs):
        for j,b in enumerate(pairs):
            assert all(reach[l][i,j] for l in length_pair)==((a&b).bit_count() in allowed)

# A cut of ANY triangle-free planar selection: use its proper three-coloring.
# Terminal (side s, color i) gets bit i and bit 3+s. Verify the whole template.
T={(s,i):(1<<i)|(1<<(3+s)) for s in range(2) for i in range(3)}
nc=0
for (s,i),(t,j) in combinations(T,2):
    if i!=j:
        l=1 if s!=t else 3
        assert reach[l][pairs.index(T[s,i]),pairs.index(T[t,j])]
        nc+=1
print("universal cut template",T,"verified distinct-color state pairs",nc,flush=True)

masks="""41e85094e6c9ea7da7 18d689f44599aca79e 1929cde44d0d979cad
1929c9f44d0d979cad 1ad619f44591aca79e 18d699f44591aca79e
149d312a6cf4acaea7 149d313a6cd4acaea7 1929f1764d0d979ca9
4a7c74399a4a79caa9 19a1f1764d0d979ca9""".split()
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def completions(m):
    # An omitted corridor has type L=(2,5) or H=(4,3). Projecting a short
    # cycle gives a simple host cycle unless it is the length-seven pair itself.
    missing=((1<<72)-1)^m
    L=H=0
    incompatible=[]
    for n,C in cycles.items():
        for I in C:
            J=[i for i in I if missing>>i&1]
            assert J or n==4
            if (n,len(J))==(3,1):
                L|=1<<J[0]                    # 1+1+3
            if (n,len(J))==(3,2):
                incompatible.append(sum(1<<i for i in J))  # 1+2+2
            if (n,len(J))==(4,1):
                H|=1<<J[0]                    # 1+1+1+2
    for c in incompatible:
        if c&L:
            H|=c&~L
    assert not L&H and all(c&L!=c for c in incompatible)
    free=missing&~(L|H)
    out=[]
    s=free
    while True:
        t=L|s
        if all(t&c!=c for c in incompatible):
            out.append(t)
        if not s: break
        s=(s-1)&free
    return missing,L,H,free,out

def cover(m):
    missing,L,H,free,out=completions(m)
    todo=out[:]
    n=len(out)
    X=lambda v,c:1+5*v+c
    low=lambda i:131+7*i
    high=lambda i:132+7*i
    count=bad=0
    first=None
    with Solver(name='g3') as S:
        add=S.add_clause
        for v in range(26):
            for i in range(5):
                add([X(v,j) for j in range(5) if j!=i])
            for t in combinations(range(5),3):
                add([-X(v,c) for c in t])
        add([X(0,0)]);add([X(0,1)])
        for i,(a,b) in enumerate(E):
            if m>>i&1:
                for c in range(5):
                    add([-X(a,c),-X(b,c)])
            else:
                z=[133+7*i+c for c in range(5)]
                add([-low(i)]+z)
                for c in range(5):
                    add([-z[c],X(a,c)]);add([-z[c],X(b,c)])
                for c,d in combinations(range(5),2):
                    add([-high(i),-X(a,c),-X(a,d),-X(b,c),-X(b,d)])
        while todo:
            t=todo[len(todo)//2]
            fixed=[low(i) if t>>i&1 else high(i) for i in bits(missing)]
            extra=[high(i) if t>>i&1 else low(i) for i in bits(free)]
            if S.solve(assumptions=fixed+extra):
                keep=extra
            elif S.solve(assumptions=fixed):
                keep=[]
                for x in extra:
                    if S.solve(assumptions=fixed+keep+[x]):
                        keep.append(x)
            else:
                if bad<4:
                    print("requires rational LP",f"{m:018x}","lower",f"{t:018x}",flush=True)
                bad+=1
                todo.remove(t)
                continue
            assert S.solve(assumptions=fixed+keep)
            pos=set(S.get_model())
            C=[sum(1<<c for c in range(5) if X(v,c) in pos) for v in range(26)]
            assert all(c in pairs for c in C)
            needL=needH=0
            for i,(a,b) in enumerate(E):
                ov=(C[a]&C[b]).bit_count()
                if m>>i&1: assert ov==0
                elif ov==0: needH|=1<<i
                elif ov==2: needL|=1<<i
            assert not (needH&t or needL&~t)
            todo=[z for z in todo if needH&z or needL&~z]
            count+=1
            if first is None: first=''.join(format(pairs.index(c),'x') for c in C)
    return (L.bit_count(),H.bit_count(),free.bit_count(),n,count,bad,first)

summary=Counter()
for text in masks:
    a,b,f,n,c,bad,first=cover(int(text,16))
    print(text,"forced_L,H,free",a,b,f,"eligible",n,"colorings",c,
          "not_(5:2)",bad,"first_coloring",first,flush=True)
    summary.update({'completions':n,'terminal_colorings':c,'not_(5:2)':bad})
print("total over the 11 masks",dict(summary),flush=True)
```
