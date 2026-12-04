```python
from itertools import combinations as cb, permutations
from collections import defaultdict, Counter
import networkx as nx

def sig(A,I):
    return sum(((A[j]>>i)&1)<<k for k,(i,j) in enumerate(cb(I,2)))
def lift(I,b):
    return sum(1<<j for i,j in enumerate(I) if b>>i&1)
def add(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)
F=[defaultdict(set) for _ in range(2)]
for P in permutations(range(6)):
    if P[0]>P[-1]: continue
    E=[0]*6
    for i,j in zip(P,P[1:]):
        E[i]|=1<<j; E[j]|=1<<i
    F[0][sig(E,range(5))].add(E[5]&31)
    F[1][sig(E,range(4))].add((E[4]&15,E[5]&15,E[5]>>4&1))
def masks(A):
    U=set(range(1<<len(A)))
    for I in cb(range(len(A)),5):
        S=sig(A,I)
        if S not in F[0]: continue
        mi=sum(1<<i for i in I)
        bad={lift(I,z) for z in F[0][S]}
        U={m for m in U if m&mi not in bad}
    return sorted(U)
def pairs(A,Z):
    ok=nx.Graph()
    ok.add_nodes_from(Z)
    bad=defaultdict(int)
    for I in cb(range(len(A)),4):
        S=sig(A,I)
        if S not in F[1]: continue
        mi=sum(1<<i for i in I)
        d=defaultdict(list)
        for z in Z: d[z&mi].append(z)
        M=[lift(I,i) for i in range(16)]
        for a,b,e in F[1][S]:
            for z in d[M[a]]:
                for w in d[M[b]]:
                    if z<=w: bad[z,w]|=1<<e
    ok.add_edges_from((z,w) for z,w in cb(Z,2) if bad[z,w]!=3)
    return ok,bad
def choices(A,on,off):
    for i,z in enumerate(A):
        if not (1<<i)&(on|off) and z&on==on and not z&off:
            yield A,i
    for z in masks(A):
        if z&on==on and not z&off:
            yield add(A,z),len(A)
def component(A,v,r):
    H=1<<r
    while True:
        t=H
        for i,z in enumerate(A):
            if H>>i&1: t|=z&~(A[v]|1<<v)
        if t==H: return t
        H=t
def split(A,v,x,y,r):
    H=component(A,v,r)
    return ((H&A[x]&~A[y]).bit_count(),(H&A[y]&~A[x]).bit_count())
cycle=tuple(1<<((i-1)%6)|1<<((i+1)%6) for i in range(6))
for vm in (35,19,51):
    base=add(cycle,vm)
    Z=masks(base)
    graph,bad=pairs(base,Z)
    print("vm",vm,"maximal pair-compatible mask sets (size:count)",
          sorted(Counter(map(len,nx.find_cliques(graph))).items()),flush=True)
    ct=Counter(); orig=Counter(); rot=Counter()
    for qm in Z:
        if qm&75!=9: continue
        A=add(base,qm)
        for B,S in choices(A,8,3|128):
            for C,T in choices(B,(1<<S)|2,1|128|8):
                ct[len(C)]+=1
                orig[split(C,6,1,0,3)]+=1
                rot[tuple(sum(split(C,*z)) for z in
                    ((1,0,2,4),(2,1,3,5),(0,1,7,S),(7,0,3,T)))]+=1
    print("paired witness seeds by order",sorted(ct.items()),"named original splits",
          sorted(orig.items()),"range of named rotated totals",
          [(min(k[i] for k in rot),max(k[i] for k in rot)) for i in range(4)],
          "all four named totals <=7",sum(n for k,n in rot.items() if max(k)<=7),flush=True)
```
