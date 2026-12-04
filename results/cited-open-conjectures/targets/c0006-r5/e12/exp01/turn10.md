```python
from itertools import combinations
from threading import Timer
from time import monotonic
import numpy as np
from pysat.card import ITotalizer
from pysat.solvers import Solver

# Extract an explicit obstruction from the one-blue near-witness. Unlike the
# original seed obstructions, this middle admits both one-end extensions.
start = monotonic()
T = {1:[11,35,37,39],2:[8,9,10],3:[9,10],4:[7,8,9,35,37,39],
     5:[7,8,9,10,35,37,39],6:[8,9,10,11,35,37,39],8:[14],9:[14],
     30:[35,36],31:[35,38],32:[35,37,38],33:[35,37],34:[35,37,39]}
V = tuple(range(1,38))  # middle positions; add 1 to get positions in [39]
E = tuple(combinations(V,2))
red = {ij for ij in E if (ij[1]-ij[0]>=6) ^ (ij[1]+1 in T.get(ij[0]+1,()))}

def minimise(V0, mode, initial, seconds):
    end = monotonic()+seconds
    es = tuple(combinations(V0,2))
    universe = V0 if mode=="vertices" else es
    top = 1
    C = [[1]]
    def new():
        nonlocal top
        top += 1
        return top
    var = {a:new() for a in universe}
    memo = {}
    def gate(is_or,*args):
        stop,skip = (1,-1) if is_or else (-1,1)
        if stop in args: return stop
        vals = tuple(sorted(set(args)-{skip}))
        if not vals: return skip
        if len(vals)==1: return vals[0]
        tag = is_or,vals
        if tag in memo: return memo[tag]
        v = memo[tag] = new()
        if is_or: C.append([-v,*vals])
        else: C.extend([[-v,w] for w in vals])
        return v
    def OR(*args): return gate(True,*args)
    def AND(*args): return gate(False,*args)
    edge = {(i,j):(AND(var[i],var[j]) if mode=="vertices" else var[i,j]) for i,j in es}
    R = {e:v for e,v in edge.items() if e in red}
    B = {e:v for e,v in edge.items() if e not in red}
    A = B
    for s in range(3,7):
        Q = {}
        for (i,j),v in B.items():
            w = (OR(*(A.get((h,j),-1) for h in V0 if i<h<j)) if s%2 else
                 OR(*(A.get((i,h),-1) for h in V0 if i<h<j)))
            z = AND(v,w)
            if z!=-1: Q[i,j]=z
        A = Q
        if s==5: D={i:OR(*(v for (u,j),v in A.items() if u==i)) for i in V0}
        if s==6: F={j:OR(*(v for (i,u),v in A.items() if u==j)) for j in V0}
    P = R
    for s in range(3,7):
        Q = {}
        for i,j in es:
            z = OR(*(AND(P[i,h],R[h,j]) for h in V0 if (i,h) in P and (h,j) in R))
            if z!=-1: Q[i,j]=z
        P = Q
        if s==5: p5 = P
    def conflict(p,X,Y):
        return OR(*(AND(v,X[i],Y[j]) for (i,j),v in p.items()))
    blocked = [conflict(P,D,D)]
    for b in V0:
        if D[b]==-1: continue
        Y={i:1 if i<b else -1 if i==b else D[i] for i in V0}
        blocked.append(OR(conflict(P,Y,Y),conflict(p5,F,Y)))
    C.append([OR(conflict(P,F,F),AND(*blocked))])
    with ITotalizer(lits=list(var.values()),ubound=min(len(initial),len(var)-1),top_id=top) as ct:
        C.extend(ct.cnf.clauses)
        cap=ct.rhs[:]
    best=tuple(initial)
    lo=0
    with Solver(name='g4',bootstrap_with=C) as sl:
        sl.set_phases([v if a in initial else -v for a,v in var.items()])
        while lo<len(best) and monotonic()<end:
            q=(lo+len(best)-1)//2
            timer=Timer(max(.01,end-monotonic()),sl.interrupt)
            timer.start()
            try: ok=sl.solve_limited(assumptions=[-cap[q]],expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                sl.clear_interrupt()
            if ok is None: break
            if ok is False: lo=q+1
            else:
                model=sl.get_model()
                best=tuple(a for a,v in var.items() if model[v-1]>0)
                assert len(best)<=q
    return lo,best

lv,S=minimise(V,"vertices",V,30)
print("minimum vertices of a blocked subset: bounds",(lv,len(S)),"middle positions",S,flush=True)
le,core=minimise(S,"edges",tuple(combinations(S,2)),35)
print("on that subset, minimum prescribed edges: bounds",(le,len(core)),flush=True)
le2,core=minimise(V,"edges",core,80)
print("over the whole middle, minimum prescribed edges: bounds",(le2,len(core)),
      "red",sorted(set(core)&red),"blue",sorted(set(core)-red),flush=True)

# Reconstruct the obstruction independently as actual walks and increasing paths.
def explain(core):
    rr=set(core)&red
    bb=set(core)-red
    vs=sorted({i for e in core for i in e})
    D,F,p5,p6={},{},{},{}
    for s in (5,6):
        for v in combinations(vs,s):
            if all(e in rr for e in zip(v,v[1:])):
                (p5 if s==5 else p6).setdefault((v[0],v[-1]),v)
            path=tuple(v[i] for i in ((0,4,1,3,2) if s==5 else (5,0,4,1,3,2)))
            if all(tuple(sorted(e)) in bb for e in zip(path,path[1:])):
                (D if s==5 else F).setdefault(path[0],path)
    def hit(p,X,Y):
        return next(((i,j,v) for (i,j),v in p.items() if i in X and j in Y),None)
    assert hit(p6,F,F) is None
    d=hit(p6,D,D)
    assert d
    i,j,path=d
    print("blue xy; also red xy unless b is",i,"or",j,": y-cycle, red path",path,
          "forced by left-starting blue walks",D[i],D[j])
    for b in (i,j):
        Y={t for t in vs if t<b or (t>b and t in D)}
        z=hit(p6,Y,Y)
        typ="y"
        if z is None: typ="xy"; z=hit(p5,F,Y)
        assert z
        a,c,path=z
        print("red xy, b =",b,":",typ+"-cycle, red path",path,
              "right-starting blue walks",[F[a]] if typ=="xy" else [],
              "left-starting blue walks",[D[t] for t in ((a,c) if typ=="y" else (c,)) if t>b])
explain(core)

# Which single forgotten colours actually destroy this middle's obstruction?
# A forgotten edge is available to neither colour. Distinguish such a partial
# completion from a genuine completion after the colour is flipped.
def branches(R,B):
    A=B
    for s in range(3,8):
        H=np.zeros_like(A)
        if s%2: H[:-1]=np.logical_or.accumulate(A[:0:-1],axis=0)[::-1]
        else: H[:,1:]=np.logical_or.accumulate(A[:,:-1],axis=1)
        A=B&H
        if s==5: D=A.any(axis=1)
        if s==6: F=A.any(axis=0)
    p5=(R@R)@(R@R)
    p6=p5@R
    if A.any() or ((p6@R)&R).any(): return None
    x=int((p6 & F[:,None] & F).sum())
    ar=np.arange(37)
    out=[]
    for b in [-1,*map(int,np.flatnonzero(D))]:
        Y=D if b<0 else (ar<b) | ((ar>b)&D)
        y=int((p6 & Y[:,None] & Y).sum())
        xy=int((p5 & F[:,None] & Y).sum()) if b>=0 else 0
        out.append((x+y+xy,b+1))
    return min(out)
R=np.zeros((37,37),dtype=bool)
for i,j in red: R[i-1,j-1]=True
B=np.triu(~R,1)
assert branches(R,B)[0]==10
live=[]
for i,j in E:
    ij=i-1,j-1
    old,new=(R,B) if R[ij] else (B,R)
    old[ij]=False
    z=branches(R,B)
    if z is not None and z[0]==0:
        new[ij]=True
        f=branches(R,B)
        live.append(((i,j),"red" if old is R else "blue",z[1],f))
        new[ij]=False
    old[ij]=True
print("all single-edge erasures permitting completion",
      "(middle edge, erased colour, winning b: 0=blue xy, best after actual flip; None=invalid middle)",
      live,flush=True)

for edge,colour,b,f in live:
    if f is None or f[0]: continue
    i,j=edge
    rr=R.copy()
    rr[i-1,j-1]^=True
    bb=np.triu(~rr,1)
    A=bb
    for s in range(3,7):
        H=np.zeros_like(A)
        if s%2: H[:-1]=np.logical_or.accumulate(A[:0:-1],axis=0)[::-1]
        else: H[:,1:]=np.logical_or.accumulate(A[:,:-1],axis=1)
        A=bb&H
        if s==5: D=A.any(axis=1)
        if s==6: F=A.any(axis=0)
    b=f[1]-1
    Y=D if b<0 else (np.arange(37)<b) | ((np.arange(37)>b)&D)
    g=np.zeros((39,39),dtype=bool)
    g[1:38,1:38],g[0,1:38],g[1:38,38],g[0,38]=rr,F,Y,b>=0
    print("survivor toggles",{i+1:l for i in range(39) if
          (l:=[j+1 for j in range(i+1,39) if g[i,j]!=(j-i>=6)])},flush=True)
    total=redcopies=bluecopies=0
    g=g.tolist()
    for a,b,c,d,e,f,h in combinations(range(39),7):
        total+=1
        redcopies+=g[a][b] and g[b][c] and g[c][d] and g[d][e] and g[e][f] and g[f][h] and g[a][h]
        bluecopies+=not (g[a][h] or g[b][h] or g[b][f] or g[c][f] or g[c][e] or g[d][e])
    print("septuples/MC7/AP7",total,redcopies,bluecopies)
    assert (total,redcopies,bluecopies)==(15380937,0,0)
```
