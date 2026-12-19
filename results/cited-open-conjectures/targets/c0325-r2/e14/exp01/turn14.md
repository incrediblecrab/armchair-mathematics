```python
from itertools import combinations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool

# Six collinear reds whose secant does NOT contain h. In dual coordinates
# put that secant at infinity: six red directions and one blue direction
# z (horizontal). All finite blues must share a row with A, B or h,
# since their horizontal secant with z needs an opposite mark.
# This test does not fix a blue skeleton, or impose a genericity assumption.
def cases(b):
    for mid in (False,True):
        # Reflect heights and swap A,B: h is at top or middle.
        M=('A','h','B') if mid else ('A','B','h')
        for ns in product(range(min(b-1,6)+1),repeat=3):
            if sum(ns)!=b-1 or (b<=10 and max(ns)>5): continue
            for pos in product(*(range(n+1) for n in ns)):
                v=tuple(zip(ns,pos))
                mirrors=[tuple((n,n-p) for n,p in v)]
                if mid: mirrors.extend([v[::-1],mirrors[0][::-1]])
                if any(w<v for w in mirrors): continue
                yield M,ns,pos

def instance(M,ns,pos):
    pool=IDPool()
    C=[]
    R=[]; blue=[]; mark={}; height={}
    for l,(a,n,p) in enumerate(zip(M,ns,pos)):
        row=list(range(sum(ns[:l])+l,sum(ns[:l])+l+n+1))
        for u in row: height[u]=l
        mark[a]=row[p]
        blue.extend(row[:p]+row[p+1:])
        R.append(row)
    A,B,h=map(mark.get,('A','B','h'))
    isb=set(blue)
    def amo(V):
        C.extend([[-x,-y] for x,y in combinations(V,2)])
    def one(V):
        C.append(V); amo(V)
    def pair(i,j): return tuple(sorted((i,j)))
    X={}; LE={}
    for U,V in combinations(R,2):
        for i,j in product(U,V):
            z=[pool.id() for _ in range(13)]; one(z); X[i,j]=z
            y=[pool.id() for _ in range(12)]
            C.extend(([-z[0],y[0]],[-y[0],z[0]]))
            for d in range(1,12):
                C.extend(([-y[d-1],y[d]],[-z[d],y[d]],[-y[d],y[d-1],z[d]]))
            LE[i,j]=y
    # a<b for true crossing parameters; ties after binning can occur
    # only in an open gap (even index), not at a marked value.
    def less(p,q,pre=()):
        for x,y in zip(LE[p],LE[q]): C.append([*pre,-y,x])
        for x,y in zip(X[p][1::2],X[q][1::2]): C.append([*pre,-x,-y])
    for U,V in combinations(R,2):
        for i,j in zip(U,U[1:]):
            for k in V: less((j,k),(i,k))
        for i in U:
            for j,k in zip(V,V[1:]): less((i,j),(i,k))
    col={}
    for i,j,k in product(*R):
        p,q,r=(i,j),(i,k),(j,k)
        s,t,u=[pool.id() for _ in range(3)]
        one([s,t,u]); col[i,j,k]=t
        less(p,q,[-s]); less(q,r,[-s]); less(r,q,[-u]); less(q,p,[-u])
        for a,b,c in zip(X[p],X[q],X[r]):
            C.extend(([-t,-a,b],[-t,-b,c],[-t,-c,a]))
    def triple(i,j,k):
        return col.get(tuple(sorted((i,j,k))))
    def connected(i,j,d):
        v=X.get(pair(i,j))
        return [] if v is None else [v[d]]
    for e in blue:
        for d in range(1,13,2):
            for x in connected(e,h,d): C.append([-x])
    for d in range(1,13,2):
        for a in (A,B):
            # Each secant determined by a finite red and this red
            # infinity point needs h or one blue, but not both.
            one([x for e in blue+[h] for x in connected(a,e,d)])
    for e,f in combinations(blue,2):
        p=pair(e,f)
        if p not in X: continue
        tr=[t for a in (A,B,h) if (t:=triple(e,f,a)) is not None]
        C.append(X[p][1::2]+tr)
        amo(tr)
        for t in tr:
            for x in X[p][1::2]: C.append([-t,-x])
    # Red pair AB is witnessed by h or exactly one blue if not already
    # witnessed by h. On a marked direction it still needs a witness.
    one([t for e in blue+[h] if (t:=triple(A,B,e)) is not None])
    # Every finite blue must witness a red pair. Every infinity red
    # must witness a blue pair (z cannot belong to a nonhorizontal ray).
    for e in blue:
        C.append([x for a in (A,B) for d in range(1,13,2) for x in connected(a,e,d)]
                 +([t] if (t:=triple(A,B,e)) is not None else []))
    for d in range(1,13,2):
        C.append([x for e,f in combinations(blue,2) for x in connected(e,f,d)])
    return C

start=monotonic()
for b in (10,9,8):
    stats=Counter(); alive=[]
    for M,ns,pos in cases(b):
        C=instance(M,ns,pos)
        with Solver(name='cadical195',bootstrap_with=C) as s:
            s.conf_budget(1800)
            res=s.solve_limited()
        stats[str(res)]+=1
        if res is not False: alive.append((M.index('h'),ns,pos,res))
    print("b",b,"six red + one blue at infinity, three distinct finite mark heights",
          dict(stats),"not excluded",alive[:15],"elapsed",round(monotonic()-start,1),flush=True)
```


