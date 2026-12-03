```python
# Test pumping at the left cap: replace a prefix w^a by w^b, preserving
# every exterior colouring, up to reordering the LEFT cap ports only. The
# suffix keeps its original rail names, so this reduction can be iterated.
import itertools, time
from functools import lru_cache
from collections import defaultdict, Counter
from pysat.solvers import Minisat22

ops=tuple(itertools.combinations(range(5),2))
P=tuple(itertools.permutations(range(5)))
radii=(1,1,2,3)
renames=tuple(tuple(ops.index(tuple(sorted((p[i],p[j])))) for i,j in ops) for p in P)
def orbit(w):
    return min(tuple(p[c] for c in seq) for seq in (w,w[::-1]) for p in renames)
@lru_cache(None)
def prep(w):
    n=2*len(w); rails=[[] for _ in range(5)]
    ds=[[0 if u==v else 99 for v in range(n)] for u in range(n)]
    def edge(u,v):ds[u][v]=ds[v][u]=1
    for z,c in enumerate(w):
        i,j=ops[c];edge(2*z,2*z+1)
        for k,v in ((i,2*z),(j,2*z+1)):
            if rails[k]:edge(rails[k][-1],v)
            rails[k].append(v)
    for k in range(n):
        for u in range(n):
            if ds[u][k]<4:
                for v in range(n):ds[u][v]=min(ds[u][v],ds[u][k]+ds[k][v])
    p=tuple(r[0] for r in rails if r)+tuple(r[-1] for r in rails if r)
    cnf=[]
    for u in range(n):
        row=tuple(4*u+c+1 for c in range(4))
        cnf.append(row);cnf.extend((-x,-y) for x,y in itertools.combinations(row,2))
        for v in range(u):
            cnf.extend((-row[c],-(4*v+c+1)) for c,r in enumerate(radii) if ds[u][v]<=r)
    geom=tuple(tuple(min(2,ds[u][v]) for v in p) for u in p)
    return n,p,ds,cnf,geom
@lru_cache(None)
def refs(w):
    n,p,ds,cnf,geom=prep(w);bins=defaultdict(set)
    with Minisat22(bootstrap_with=cnf) as s:
        while s.solve():
            m=set(s.get_model())
            word=tuple(next(c for c in range(4) if 4*u+c+1 in m) for u in range(n))
            s.add_clause([-(4*u+c+1) for u,c in enumerate(word)])
            h=tuple(word[u] for u in p)
            if next((c for c in h if c<2),0)==1:continue
            cd=tuple(tuple(min([r]+[ds[u][v] for v in range(n) if word[v]==c]) for c,r in ((2,2),(3,3))) for u in p)
            bins[h].add(cd)
    rows=[]
    for h,cc in bins.items():
        maximal=[]
        for a in sorted(cc,key=lambda a:-sum(c+d for c,d in a)):
            if any(all(c<=x and d<=y for (c,d),(x,y) in zip(a,b)) for b in maximal):continue
            maximal.append(a)
            rows.append(tuple((v,c,d) for v,(c,d) in zip(h,a)))
    return geom,sorted(rows,key=lambda a:-sum(c+d for h,c,d in a))
queries=0
def pump(w,a,b):
    global queries
    og,rows=refs(w*a);n,p,ds,cnf,geom=prep(w*b);K=len(p)//2
    lit={(i,h,c,d):(4*u+h+1,)+tuple(-(4*v+k+1) for k,r in ((2,c),(3,d)) for v in range(n) if ds[u][v]<r)
         for i,u in enumerate(p) for h in range(4) for c in range(3) for d in range(4)}
    with Minisat22(bootstrap_with=cnf) as sol:
        cache={}
        for perm in itertools.permutations(range(K)):
            q=perm+tuple(range(K,2*K))
            if any(geom[i][j]<og[q[i]][q[j]] for i in range(2*K) for j in range(i)):continue
            for row in rows:
                t=tuple(row[j] for j in q)
                if t not in cache:
                    queries+=1
                    cache[t]=sol.solve(assumptions=[l for i,(h,c,d) in enumerate(t) for l in lit[i,h,c,d]])
                if not cache[t]:break
            else:return (a,b,perm,len(rows))
    return None

start=time.monotonic();maxbase=0
for d in range(1,5):
    ws=sorted({orbit(w) for w in itertools.product(range(10),repeat=d)})
    failed=[]; hist=Counter();need=defaultdict(list)
    for w in ws:
        rule=None
        for b in range(2,9):
            for a in range(1,min(b-1,6//d)+1):
                rule=pump(w,a,b)
                if rule:break
            if rule:break
        if not rule:failed.append("".join(map(str,w)))
        else:
            a,b,q,n=rule;hist[a,b]+=1
            if d*(b-1)>6:need[b-1].append("".join(map(str,w)))
            maxbase=max(maxbase,b-1)
            if d<=3: print("motif","".join(map(str,w)),"pump",rule,flush=True)
    print("length",d,"orbits",len(ws),"pump census",dict(hist),"failed",failed,
          "base exponents beyond depth 6",dict(need),"seconds",round(time.monotonic()-start,2),flush=True)
    if time.monotonic()-start>175:break
print("SAT row queries",queries,"maximum finite base exponent needed for successful rules",maxbase)
# A compact explicit table for the (single rung -> four rungs) certificate:
# each output is four two-letter columns; right-edge terminal order is kept.
w=(0,);a,b,q,n=pump(w,1,4)
nn,p,ds,cnf,geom=prep(w*b);old,rows=refs(w)
with Minisat22(bootstrap_with=cnf) as s:
    for row in rows:
        t=tuple(row[j] for j in q+tuple(range(2,4)))
        asm=[4*u+h+1 for u,(h,c,d) in zip(p,t)]
        asm.extend(-(4*v+k+1) for u,(h,c,d) in zip(p,t) for k,r in ((2,c),(3,d)) for v in range(nn) if ds[u][v]<r)
        assert s.solve(assumptions=asm)
        m=set(s.get_model())
        word="".join("ABCD"[next(c for c in range(4) if 4*u+c+1 in m)] for u in range(nn))
        print("rung","".join("ABCD"[s[0]] for s in row[:2]),"->"," ".join(word[i:i+2] for i in range(0,8,2)))
```
