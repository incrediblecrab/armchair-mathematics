```python
from pathlib import Path
from math import prod
from collections import Counter
import tempfile, subprocess, sys

worker = r'''
import sys, time
from itertools import combinations
from math import prod
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool

m=int(sys.argv[1]); n=5*m+3; target=2*m+2
solver=Solver(name="cadical195")
pool=IDPool()
var=pool.id
add=solver.add_clause
def red(a,b):
    if 7 in (a,b): return min(a,b) in (3,5,6)
    return {a,b}!={5,6} and (a%5-b%5)%5 in (1,4)
bm=[sum(1<<b for b in range(8) if not red(a,b)) for a in range(8)]
def common(s):
    v=255
    for a in range(8):
        if s>>a&1:v &= bm[a]
    return v
rect=[(s,common(s)) for s in range(1,256) if common(s) and common(common(s))==s]
cap=np.array([m]*5+[1]*3,dtype=np.int16)
shape=tuple(int(x)+1 for x in cap); size=prod(shape)
V=np.array(np.unravel_index(np.arange(size),shape),dtype=np.int16).T
step=[prod(shape[a+1:]) for a in range(8)]
depth=V.sum(axis=1)
layers=[np.flatnonzero(depth==k) for k in range(n+1)]
def members(mask):return [a for a in range(8) if mask>>a&1]
sums={s:V[:,members(s)].sum(axis=1,dtype=np.int16)
      for s in set(bm)|{x for p in rect for x in p}}
good=np.ones(size,dtype=bool)
for a,b in rect:good &= (sums[a]<=m)|(sums[b][-1]-sums[b]<=m)
C=np.minimum(m,np.minimum(depth,n-depth))
D=np.minimum(m,np.minimum(depth,n-1-depth))
cost=np.array([np.maximum(0,C-sums[b])+np.maximum(0,D-sums[b][-1]+1+sums[b])
               for b in bm])
slack=sum(n-e for e in range(1,2*m+1))-(n*(n-1)//2-5*m*m-5*m-2)
F=np.full(size,1000,dtype=np.int16); G=F.copy(); F[0]=G[-1]=0
arcs=[]
for k in range(n):
    S=layers[k];S=S[good[S]]
    row=[]
    for a in range(8):
        I=S[V[S,a]<cap[a]]; I=I[good[I+step[a]]]; J=I+step[a]
        F[J]=np.minimum(F[J],F[I]+cost[a,I]);row.append(I)
    arcs.append(row)
for row in reversed(arcs):
    for a,I in enumerate(row):
        J=I+step[a];G[I]=np.minimum(G[I],cost[a,I]+G[J])
live=good & (F+G<=slack)
W=[[var(("w",i,a)) for a in range(8)] for i in range(n)]
for row in W:
    add(row)
    for x,y in combinations(row,2):add([-x,-y])
# Reflection interchanges 0/1, 2/4, u/v; 3 and x are fixed.
for a in (1,4,6):add([-W[0][a]])
Q=[q for q in range(1,256) if common(q)==q and int(cap[members(q)].sum())==target-1]
def rank(q,i,g):return var(("count",q,i,g))
state={int(z):var(("cut",int(z))) for z in np.flatnonzero(live)}
add([state[0]])
for k in range(n):
    for Z in layers[k][live[layers[k]]]:
        z=int(Z); v=state[z]
        for q in Q:add([-v,rank(q,k,int(sums[q][z]))])
        choices=[]
        for a in range(8):
            j=z+step[a]
            if V[z,a]<cap[a] and live[j] and F[z]+cost[a,z]+G[j]<=slack:
                add([-v,-W[k][a],state[j]])
                choices.append(W[k][a])
        add([-v]+choices)
for q in Q:
    ins=members(q);outs=[a for a in range(8) if a not in ins]
    # At projected position h of Q, record whether its type is red to a.
    def blocker(h,a):return var(("blocker",q,h,a))
    for k in range(n):
        S=layers[k][live[layers[k]]]
        for G0 in np.unique(sums[q][S]):
            g=int(G0);p=rank(q,k,g)
            if g<target-1:
                for b in ins:
                    for a in outs:
                        x=blocker(g,a)
                        add([-p,-W[k][b],x if red(a,b) else -x])
            # Insert the outsider at index g into the ordered (target-1)-clique.
            # Its one or two neighbours are obtained directly from the AP traversal.
            seq=[]
            for j in range(target//2):seq.extend((j,target-1-j))
            s=seq.index(g)
            nbr=seq[max(0,s-1):s]+seq[s+1:s+2]
            h=[j-(j>g) for j in nbr]
            for a in outs:add([-p,-W[k][a]]+[blocker(i,a) for i in h])

B={}
for j in range(n):
    compatible=[]
    for a in range(8):
        v=var(("compatible",j,a));compatible.append(v)
        for b in range(8):
            add([-W[j][b],-v if red(a,b) else v])
    for i in range(j):
        v=var(("blue",i,j));B[i,j]=v
        for a in range(8):
            add([-W[i][a],-compatible[a],v])
            add([-W[i][a],compatible[a],-v])

# A row bound is an even number of edges ending on its left vertex;
# a column bound is an odd number ending on its right vertex.
rows={};cols={}
for i in range(n):
    for j in reversed(range(i+1,n)):
        v=B[i,j]
        for h in range(1,min(m,i,n-j)+1):
            x=var(("row",i,j,h)); rows[i,j,h]=x
            y=rows.get((i,j+1,h))
            if y:add([-y,x])
            y=cols.get((i-1,j,h-1))
            if y:add([-y,-v,x])
        for h in range(min(m,i,n-1-j)+1):
            x=var(("col",i,j,h)) if h<m else None
            if x:cols[i,j,h]=x
            dest=[x] if x else []
            y=cols.get((i-1,j,h))
            if y:add([-y]+dest)
            if not h:add([-v]+dest)
            else:
                y=rows.get((i,j+1,h))
                if y:add([-y,-v]+dest)
print("SAT model m, cut states, saturated cliques, vars, clauses:",
      m,len(state),Q,pool.top,solver.nof_clauses(),flush=True)
start=time.monotonic()
for budget in (30000,100000,250000,600000,1500000):
    solver.conf_budget(budget)
    ans=solver.solve_limited()
    print("m, result, conflicts, seconds:",m,ans,solver.accum_stats()["conflicts"],
          round(time.monotonic()-start,1),flush=True)
    if ans is not None:break
if ans:
    model=set(solver.get_model())
    w=[next(a for a in range(8) if W[i][a] in model) for i in range(n)]
    from functools import cache
    @cache
    def tail(lo,hi,prev,left,need):
        if need==0:return 1
        if hi-lo+1<need:return 0
        if left:
            return sum(tail(i+1,hi,w[i],False,need-1) for i in range(lo,hi-need+2)
                       if not red(prev,w[i]))
        return sum(tail(lo,i-1,w[i],True,need-1) for i in range(lo+need-1,hi+1)
                   if not red(prev,w[i]))
    ct=sum(tail(i+1,n-1,w[i],False,target-1) for i in range(n-target+1))
    edges=sum(red(a,b) for a,b in combinations(w,2))
    triangles=sum(red(a,b) and red(b,c) and red(a,c) for a,b,c in combinations(w,3))
    print("word, red edges, triangles, blue target:",''.join(map(str,w)),edges,triangles,ct,flush=True)
    assert ct==triangles==0
'''
with tempfile.TemporaryDirectory() as td:
    script=Path(td)/"sat.py"
    script.write_text(worker)
    for m,seconds in [(6,65),(7,210)]:
        try:
            subprocess.run([sys.executable,str(script),str(m)],timeout=seconds,check=True)
        except subprocess.TimeoutExpired:
            print("m",m,"SAT time limit; no SAT conclusion",flush=True)
```
