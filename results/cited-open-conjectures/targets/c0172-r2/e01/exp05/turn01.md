```python
from pathlib import Path
import tempfile
root = Path(tempfile.mkdtemp(prefix="wheel_sectors_"))
lib = root / "sectors.py"
lib.write_text(r'''
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from pysat.solvers import Solver

def edge(u,v):
    return (u,v) if u<v else (v,u)

def tri_edges(t):
    return {edge(u,v) for u,v in combinations(t,2)}

def triang(p):
    if len(p)<3:
        yield ()
    else:
        for i in range(1,len(p)-1):
            for x in triang(p[:i+1]):
                for y in triang(p[i:]):
                    yield ((p[0],p[i],p[-1]),)+x+y

def canon(ports,E):
    V=sorted(set(sum((list(e) for e in E),[])))
    private=set(V)-{0,*ports}
    groups={}
    for v in private:
        sig=(tuple(edge(v,u) in E for u in (0,*ports)),sum(v in e for e in E))
        groups.setdefault(sig,[]).append(v)
    best=None
    for blocks in product(*(permutations(groups[s]) for s in sorted(groups))):
        order=sum((tuple(b) for b in blocks),())
        m={u:i+5 for i,u in enumerate(order)}
        code=tuple(sorted(edge(m.get(u,u),m.get(v,v)) for u,v in E))
        if best is None or code<best: best=code
    return (ports,best)

@lru_cache(None)
def alphabet(cap=5):
    out={}
    for L,R,w in product(range(2),repeat=3):
        a,b=1,3
        A=a if L else 2
        B=b if R else 4
        ports=(a,A,b,B)
        arc=(A,5,B) if w else (A,B)
        outer=[edge(*e) for e in zip(arc,arc[1:])]
        p=tuple(dict.fromkeys((a,*arc,b)))
        options=list(triang(p))
        if len(p)>=4:
            options.append(tuple((6,p[i-1],p[i]) for i in range(len(p))))
        for j,ann in enumerate(options):
            faces=((0,a,b),)+ann
            base=set.union(*(tri_edges(t) for t in faces))
            for notch in [-1,*range(len(outer))]:
                E0=base.copy()
                F=list(faces)
                if notch>=0:
                    e=outer[notch]
                    touched=[t for t in F if set(e)<=set(t)]
                    assert len(touched)==1
                    F.remove(touched[0])
                    E0.remove(e)
                for octidx in [-1,*range(len(F))]:
                    for gm in range(1<<len(F)):
                        if octidx>=0 and gm>>octidx&1: continue
                        k0=w+int(6 in set().union(*map(set,faces)))+3*(octidx>=0)+gm.bit_count()
                        if k0>cap: continue
                        E1=E0.copy()
                        for i,t in enumerate(F):
                            if gm>>i&1:
                                E1.update(edge(10+i,v) for v in t)
                            if i==octidx:
                                ins=(20,21,22)
                                E1.update(tri_edges(ins))
                                E1.update(edge(ins[x],t[y]) for x in range(3) for y in range(3) if x!=y)
                        for em in range(1<<len(outer)):
                            if notch>=0 and em>>notch&1 or k0+em.bit_count()>cap: continue
                            E=E1.copy()
                            for i,e in enumerate(outer):
                                if em>>i&1: E.update(edge(30+i,v) for v in e)
                            key=canon(ports,E)
                            out.setdefault(key,(L,R,w,j,notch,octidx,gm,em))
    return out

def flip(s):
    (a,A,b,B),E=s
    m={1:3,2:4,3:1,4:2}
    return canon((1,m[B],3,m[A]),{edge(m.get(u,u),m.get(v,v)) for u,v in E})

def graph(word):
    n=len(word)
    assert n>=3
    adj=[set() for _ in range(1+2*n)]
    locs=[]
    for i,((a,A,b,B),E) in enumerate(word):
        j=(i+1)%n
        assert (b==B)==(word[j][0][0]==word[j][0][1])
        m={0:0,1:1+2*i,3:1+2*j}
        if A!=a: m[A]=2+2*i
        if B!=b: m[B]=2+2*j
        for u,v in E:
            for z in (u,v):
                if z not in m:
                    m[z]=len(adj); adj.append(set())
            x,y=m[u],m[v]
            assert x!=y
            adj[x].add(y);adj[y].add(x)
        locs.append(m)
    # Drop unused slots of contracted rungs.
    used=[i for i,N in enumerate(adj) if N]
    ren={u:i for i,u in enumerate(used)}
    return [set(ren[v] for v in adj[u]) for u in used], [{u:ren[v] for u,v in m.items()} for m in locs]

def sat(adj,hubgoal=3):
    def var(v,c): return 1+4*v+c
    cl=[[var(0,0)]]
    for v,N in enumerate(adj):
        vs=[var(v,c) for c in range(4)]
        cl.append(vs)
        cl.extend([-a,-b] for a,b in combinations(vs,2))
        t=hubgoal if v==0 else min(3,len(N))
        if t:
            for Q in combinations(range(4),5-t):
                cl.append([var(u,c) for u in N for c in Q])
    with Solver(name='g3',bootstrap_with=cl) as s:
        if not s.solve(): return None
        pos=set(x for x in s.get_model() if x>0)
        col=[next(c for c in range(4) if var(v,c) in pos) for v in range(len(adj))]
    assert all(len({col[u] for u in N}) >= (hubgoal if v==0 else min(3,len(N))) for v,N in enumerate(adj))
    return col
''')
import sys
sys.path.insert(0,str(root))
from sectors import *
A=alphabet()
print("library",lib,flush=True)
print("alphabet by left/right contraction:",sorted(Counter((a==x,b==y) for (a,x,b,y),E in A).items()),flush=True)
print("private vertex histogram:",sorted(Counter(len({u for e in E for u in e if u>=5}) for P,E in A).items()),flush=True)
res=Counter()
hard=[]
missing_reflections=0
for s,desc in A.items():
    a,x,b,y=s[0]
    if (a==x)==(b==y):
        word=[s]*3
    else:
        rev=flip(s)
        missing_reflections+=rev not in A
        word=[s,rev]*2
    adj,_=graph(word)
    c=sat(adj)
    if c is None:
        print("UNSAT candidate:",desc,word,adj,flush=True)
        break
    d=len(adj[0])
    mx=4 if d>=4 and (len({c[v] for v in adj[0]})==4 or sat(adj,4) is not None) else 3
    res[len(word),d,mx]+=1
    if d>=4 and mx==3 and len(hard)<10: hard.append(desc)
else:
    print("solved all homogeneous/alternating-reflection seed words")
print("counts (length,hub degree,max attained hub colors):",sorted(res.items()))
print("missing reflections",missing_reflections,"examples with degree>=4 but max=3",hard)
```
