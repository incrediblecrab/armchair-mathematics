```python
import os, tempfile, sys, importlib.util, shutil
work = tempfile.mkdtemp(prefix="pentagon_pack_")
src = r'''
from itertools import permutations, combinations, product
from collections import Counter, deque
from pysat.solvers import Solver

RAD = (1,1,2,3)
def cycle(row):
    return list(zip(row, row[1:] + row[:1]))
def graph(n, edges):
    g = [[] for _ in range(n)]
    for a,b in edges:
        assert a != b and b not in g[a]
        g[a].append(b); g[b].append(a)
    assert all(len(q)==3 for q in g)
    return g
def distances(g):
    D = []
    for s in range(len(g)):
        d = [-1]*len(g); d[s]=0; q=[s]
        for x in q:
            for y in g[x]:
                if d[y]<0: d[y]=d[x]+1; q.append(y)
        assert len(q)==len(g)
        D.append(d)
    return D
def cnf(D):
    C=[]
    for v,row in enumerate(D):
        xs=[4*v+c+1 for c in range(4)]
        C.append(xs)
        C.extend([-i,-j] for i,j in combinations(xs,2))
        for w in range(v):
            d=row[w]
            for c,r in enumerate(RAD):
                if d<=r: C.append([-xs[c],-(4*w+c+1)])
    return C
def witness(g,D=None):
    if D is None: D=distances(g)
    with Solver(name='g4',bootstrap_with=cnf(D)) as s:
        if not s.solve(): return None
        M=set(s.get_model())
    x=[next(c for c in range(4) if 4*v+c+1 in M) for v in range(len(g))]
    mins=[min((D[i][j] for i,j in combinations(range(len(g)),2) if x[i]==x[j]==c),default=999) for c in range(4)]
    assert all(m>r for m,r in zip(mins,RAD))
    return ''.join(map(str,x)),mins
def prism(last):
    rows=['13524','02345','01345','01425','01235',last]
    E=[]; port={}
    for i,row in enumerate(rows):
        E+=cycle(list(range(5*i,5*i+5)))
        for k,j in enumerate(row): port[i,int(j)]=5*i+k
    offset=30
    for i,j in combinations(range(6),2):
        a,b=port[i,j],port[j,i]
        if {i,j}<={0,3,4} or {i,j}<={1,2,5}:
            h=offset; offset+=6
            E+=cycle([h,h+1,h+2])+cycle([h+3,h+4,h+5])
            E += [(a,h),(h+3,b),(h+1,h+4),(h+2,h+5)]
        else: E.append((a,b))
    return graph(offset,E)
ROWS=['02413','03124','02314','01234','01234','01234']
MULT={(0,4):2,(1,3):2,(1,5):2,(2,4):2,(0,5):3,(2,3):3,(1,4):1}
PENTS=[cycle([5*i+int(k) for k in row]) for i,row in enumerate(ROWS)]
def links():
    nbr=[[] for i in range(6)]
    for (i,j),m in MULT.items():
        nbr[i]+= [(j,k) for k in range(m)]; nbr[j]+= [(i,k) for k in range(m)]
    return {(i,j,k):(5*i+sorted(nbr[i]).index((j,k)),5*j+sorted(nbr[j]).index((i,k))) for (i,j),m in MULT.items() for k in range(m)}
L=links()
def theta(p,q):
    E=sum(PENTS[1:5],[])
    for k,i in enumerate((0,5)):
        u,v,w,y,z=[5*i+d for d in range(5)]
        s,t=30+2*k,31+2*k
        E += [(s,u),(u,t),(s,v),(v,w),(w,t),(s,y),(y,z),(z,t)]
    def f(a):
        if a<5: return p[a]
        if a>=25: return 25+q[a-25]
        return a
    return graph(34,E+[(f(a),f(b)) for a,b in L.values()])
CAP=cycle([0,3,9,2,1,8])+cycle([4,7,12])+cycle([5,6,13])+[(0,10),(2,10),(10,11),(4,11),(5,11),(6,7),(12,13)]
def cap(p,q):
    E=sum(PENTS,[]); deleted=set()
    for (i,j),h,(keep,perm) in zip([(0,5),(2,3)],[30,44],[p,q]):
        E += [(h+a,h+b) for a,b in CAP]
        ends=[]
        for k in range(3):
            if k!=keep:
                deleted.add((i,j,k)); ends.extend(L[i,j,k])
        E+=list(zip(ends,[h+a for a in perm]))
    return graph(58,E+[edge for key,edge in L.items() if key not in deleted])
def canon(g,D):
    # Distance histograms are invariant. Individualize unresolved cells
    # after equitable refinement, minimizing the labelled adjacency code.
    n=len(g)
    def ranks(keys):
        d={k:i for i,k in enumerate(sorted(set(keys)))}
        return [d[k] for k in keys]
    start=ranks([tuple(sorted(row)) for row in D])
    def rec(col):
        while True:
            new=ranks([(col[i],tuple(sorted(col[j] for j in g[i]))) for i in range(n)])
            if new==col: break
            col=new
        cells={}
        for i,k in enumerate(col): cells.setdefault(k,[]).append(i)
        if len(cells)==n:
            return bytes(v for k in range(n) for v in sorted(col[j] for j in g[cells[k][0]]))
        _,_,cell=min((len(c),k,c) for k,c in cells.items() if len(c)>1)
        vals=[]
        for i in cell:
            cl=col.copy(); cl[i]=len(cells)
            vals.append(rec(cl))
        return min(vals)
    return rec(start)
'''
path=os.path.join(work,'experiment.py')
open(path,'w').write(src)
sys.path.insert(0,work)
from experiment import *
print("work",work,flush=True)
print("counting tools",[(t,shutil.which(t)) for t in ('g++','d4','ganak','sharpSAT','clingo')],[(t,importlib.util.find_spec(t) is not None) for t in ('dd','pynauty','igraph','numba','opt_einsum')],flush=True)
for last in ('01234','01324'):
    g=prism(last)
    print("prism",last,witness(g),flush=True)

import pickle, time
P=list(permutations(range(5)))
# Exchange the two length-three paths, and/or reverse all three paths.
autos=[(0,1,2,3,4),(0,3,4,1,2),(0,2,1,4,3),(0,4,3,2,1)]
T=[p for p in P if p==min(tuple(a[i] for i in p) for a in autos)]
C=list(product(range(3), permutations((1,3,8,9))))
assert len(T)==30 and len(C)==72
for name,build,opts,weight in [('theta',theta,T,16),('cap',cap,C,1)]:
    start=time.monotonic(); reps={}; counts=Counter()
    for p,q in product(opts,repeat=2):
        g=build(p,q); D=distances(g); k=canon(g,D)
        counts[k]+=weight
        if k not in reps:
            w=witness(g,D); reps[k]=(p,q,w)
            if w is None: print("NEGATIVE",name,p,q,flush=True)
    records=[(counts[k],*v) for k,v in reps.items()]
    with open(os.path.join(work,name+'.pkl'),'wb') as f: pickle.dump(records,f)
    print(name,"labelled",sum(counts.values()),"isomorphism classes",len(reps),
          "orbit size histogram",sorted(Counter(counts.values()).items()),
          "UNSAT classes",sum(v[-1] is None for v in reps.values()),
          "first",records[0],"seconds",round(time.monotonic()-start,2),flush=True)
```
