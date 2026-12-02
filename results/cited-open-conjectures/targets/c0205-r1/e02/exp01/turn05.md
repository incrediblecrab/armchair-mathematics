```python
from itertools import combinations
from collections import Counter
import numpy as np
from time import monotonic

t0=monotonic()
Hs=[
(1,3,6,8,24,48),
(2,2,6,8,24,48),(2,4,6,8,24,48),(0,1,7,8,24,48),(0,3,5,8,24,48),
(1,2,6,8,24,48),(1,2,14,16,16,48),(1,2,14,16,32,48),(1,6,10,16,16,48),
(1,6,10,16,32,48),(3,4,4,8,24,48),(3,4,12,16,16,48),(3,4,12,16,32,48),
(3,4,4,4,8,56),(3,4,4,4,24,40),(1,1,14,16,16,48),(1,1,14,16,32,48),
(1,1,2,6,8,56),(1,1,2,6,24,40),(7,8,24,32,32,32),(1,3,4,12,16,48)]
V=range(12); X=range(6); Y=range(6,12); ALL=4095
pc=int.bit_count
bits=[tuple(i for i in V if m>>i&1) for m in range(4096)]
seps=[(1<<i)|(1<<j) for i,j in combinations(V,2)]
def arc(i,j): return 1<<(12*i+j)
def rect(l,r): return sum(r<<(12*i) for i in bits[l])
def propagate(lo,hi,groups):
    while True:
        orig=lo,hi
        for g,a,b in groups:
            p=hi&g; q=lo&g
            if pc(p)<a or pc(q)>b: return None
            if pc(p)==a: lo|=p
            if pc(q)==b: hi&=~(g^q)
            if lo&~hi: return None
        if orig==(lo,hi): return lo,hi

def compute(H):
    E=[(i,j) for i in Y for j in bits[H[i-6]]]; h=len(E)
    G=[set() for i in V]
    for i,j in E: G[i].add(j); G[j].add(i)
    def budget_bound(root,exclude):
        seen={exclude,root}; queue=[root]
        for x in queue:
            for y in G[x]-seen: queue.append(y); seen.add(y)
        return len(queue)+sum(len(G[x])==1 for x in queue)
    heavy=sum(arc(i,j) for i,j in E)
    allowed=heavy|sum(arc(i,j) for i in V for j in V if i!=j and not(i in Y and j in X))
    glob=[]
    for i in V:
        glob.append((rect(1<<i,ALL),3+(i in Y),3 if i in X else h-5))
        glob.append((rect(ALL,1<<i),3+(i in X),3 if i in Y else h-5))
    glob.append((rect(63,4032),3,h-6))
    if h==9:
        glob.extend((rect(1<<i,4032),0,1) for i in X)
        glob.extend((rect(63,1<<i),0,1) for i in Y)
    D=[]
    for u,v in E:
        # Component budgets on either side of uv give |L|-1 >= B(u,v)
        # and |L|-1 <= 8-B(v,u), where B = vertex count + original leaf count.
        a=budget_bound(u,v)+1; b=9-budget_bound(v,u)
        U=1<<u; J=1<<v; ee=arc(u,v)
        opts=[]
        for l in range(4096):
            if not (a<=pc(l)<=b and l&U and not l&J): continue
            for s in seps:
                if s&(l|J): continue
                r=ALL^l^s
                banned=rect(l,r)^ee
                if banned&heavy: continue
                gs=[(rect(l^U,1<<j),1,12) for j in bits[s|U]]
                gs.extend((rect(1<<i,r^J),1,12) for i in bits[s|J])
                res=propagate(heavy,allowed&~banned,glob+gs)
                if res is not None: opts.append((l,r,*res))
        D.append(opts)
    return E,D,glob

def ac(E,D,glob):
    # A Boolean variable for each surviving (edge,partition). One positive
    # clause per edge. A pair receives a negative binary clause when forbidden.
    n=len(E); supports={}; sizes=[len(d) for d in D]
    if min(sizes)==0: return 'initial-empty',sizes.index(0),sizes
    for i,j in combinations(range(n),2):
        out=[0]*sizes[i]; rev=[0]*sizes[j]
        samehead=E[i][1]==E[j][1]; sametail=E[i][0]==E[j][0]
        for x,(l,r,low,hi) in enumerate(D[i]):
            for y,(ll,rr,low2,hi2) in enumerate(D[j]):
                if (samehead and l&ll) or (sametail and r&rr) or low&~hi2 or low2&~hi: continue
                if propagate(low|low2, hi&hi2,glob) is not None:
                    out[x]|=1<<y; rev[y]|=1<<x
        supports[i,j]=out; supports[j,i]=rev
        if not any(out): return 'empty-pair',(i,j),sizes
    def indices(a):
        while a:
            b=a&-a; yield b.bit_length()-1; a^=b
    nodes=0; proof=[]; models=[]
    def visit(dom):
        nonlocal nodes
        nodes+=1
        while True:
            orig=dom[:]
            for i in range(n):
                for j in range(n):
                    if i==j: continue
                    keep=0; ss=supports[i,j]
                    for x in indices(dom[i]):
                        if ss[x]&dom[j]: keep|=1<<x
                    dom[i]=keep
                    if not keep:
                        proof.append(('empty',i,j)); return False
            if orig==dom: break
        if all(pc(m)==1 for m in dom):
            models.append([m.bit_length()-1 for m in dom]); return True
        i=min((i for i in range(n) if pc(dom[i])>1),key=lambda i:(pc(dom[i]),i))
        proof.append(('split',i,pc(dom[i])))
        for x in indices(dom[i]):
            child=dom[:]; child[i]=1<<x
            if visit(child): return True
        return False
    sat=visit([(1<<s)-1 for s in sizes])
    return ('pair-compatible' if sat else 'refuted'),nodes,sizes,(models if sat else proof[:40])
for k,H in enumerate(Hs):
    E,D,glob=compute(H)
    print(k,'edges',E,'certificate',ac(E,D,glob),'sec',round(monotonic()-t0,2),flush=True)
```
