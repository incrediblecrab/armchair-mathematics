```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import time

# Arbitrary length seam on the hub rim of a one-interior-vertex side.
# On the complementary rim arc, each rim edge can carry an arbitrary
# nonempty partially marked polygon wing. The preceding edge-rooted
# antichain computation says a single unmarked ear is the hardest wing.
# Each hub triangle has an independent mark. Test whether a fully marked
# wheel auxiliary cap (rim = the seam plus its closing edge) suffices.
start=time.monotonic()
sat=lambda m: 15 if m.bit_count()>=3 else m
colors=range(4)
# Hub color 0; start rim endpoint 1. Endpoints of the seam can be made
# distinct by using the closing edge of the auxiliary wheel. Normalize the
# other endpoint to 2. At worst the seam supplies just these two colors.
# State (last rim color, supply to last rim vertex, supply to hub).
S=[(x,a,b) for x in colors for a in range(1,16) if sat(a)==a and a&1
   for b in range(1,16) if sat(b)==b and (b&6)==6 and b>>x&1]
sid={s:i for i,s in enumerate(S)}
def bits(X):
    while X:
        z=X&-X; X-=z
        yield z.bit_length()-1
def union(it):
    v=0
    for x in it: v|=x
    return v
down=[union(1<<j for j,(y,c,d) in enumerate(S)
            if x==y and a&c==c and b&d==d) for x,a,b in S]
symbols=list(product((0,1),repeat=2)) # (wing, marked hub triangle)
def rows(ear,mark):
    mat=[]
    for x,a,b in S:
        out=0
        for y in colors:
            if ear and x==y or mark and (0 in (x,y) or x==y): continue
            for z in (colors if ear else (-1,)):
                extra=1<<z if ear else 0
                if not mark and sat(a|1<<y|extra)!=15: continue
                A=15 if mark else sat(1|1<<x|extra)
                B=15 if mark else sat(b|1<<y)
                out|=down[sid[y,A,B]]
        mat.append(out)
    return mat
mats=[rows(*s) for s in symbols]
def step(X,m): return union(m[j] for j in bits(X))
def minimal(D):
    out={}
    for x in sorted(D,key=lambda x:(x.bit_count(),x)):
        if not any(a&x==a for a in out): out[x]=D[x]
    return out
F=1<<sid[1,15,6] # start endpoint exempt
accept=union(1<<j for j,(y,a,b) in enumerate(S) if y==2 and b==15)
# Track exact t=1 separately: then no complementary rim vertex exists.
D={step(F,m):(symbols[j],) for j,m in enumerate(mats)}
print("spoke states",len(S),"one-edge complementary arc",[(symbols[j],bool(step(F,m)&accept)) for j,m in enumerate(mats)],flush=True)
D=minimal({step(x,m):w+(symbols[j],) for x,w in D.items() for j,m in enumerate(mats)})
seen={}; total=0; checked=Counter()
while True:
    seen2=minimal(seen|D)
    fresh={x:w for x,w in seen2.items() if x not in seen}
    seen=seen2
    if not fresh: break
    D={}
    for x,w in fresh.items():
        checked[bool(x&accept)]+=1
        for j,m in enumerate(mats):
            D.setdefault(step(x,m),w+(symbols[j],)); total+=1
print("length >=2 complementary arcs: closed antichain size",len(seen),"transitions",total,
      "evaluated",dict(checked),"rejecting minimal words",[(w,x.bit_count()) for x,w in seen.items() if not x&accept],flush=True)

# For exceptions, test how the endpoint-equality choice, a third color
# already present on the seam, or a marked seam triangle changes acceptance.
for w in sorted(set([((0,0),),((1,0),)]+[w for x,w in seen.items() if not x&accept]),key=lambda w:(len(w),w)):
    def raw(end,seed):
        V={(1,15,seed)}
        for e,m in w:
            W=set()
            for x,a,b in V:
                for y in colors:
                    if e and x==y or m and (0 in (x,y) or x==y): continue
                    for z in (colors if e else (-1,)):
                        extra=1<<z if e else 0
                        if not m and sat(a|1<<y|extra)!=15: continue
                        W.add((y,15 if m else sat(1|1<<x|extra),15 if m else sat(b|1<<y)))
            V=W
        return any(y==end and b==15 for y,a,b in V)
    print("word, accepts [different endpoints + two colors, different + three, equal + two, equal + three]",
          w,[raw(e,b) for e,b in ((2,6),(2,15),(1,6),(1,15))])

# Independent exact enumeration for both linear and cyclic seam traces on
# an explicitly assembled small marked graph. No properness is imposed,
# except for fixing the seam to a proper trace supplied by a cap.
from pysat.solvers import Solver
def direct(k,w,sm):
    rim=k+len(w)-1
    faces=[]; extra=rim+1
    for j in range(rim):
        u,v=j+1,1+(j+1)%rim
        e,m=(0,sm>>j&1) if j<k-1 else w[j-k+1]
        if m:
            faces.extend([(0,u,extra),(u,v,extra),(v,0,extra)]); extra+=1
        else: faces.append((0,u,v))
        if e: faces.append((u,v,extra)); extra+=1
    adj=[set() for _ in range(extra)]
    for f in faces:
        for u,v in combinations(f,2): adj[u].add(v); adj[v].add(u)
    var=lambda v,c: 1+4*v+c
    with Solver(name='g3') as sol:
        for v,N in enumerate(adj):
            sol.add_clause([var(v,c) for c in colors])
            for a,b in combinations(colors,2): sol.add_clause([-var(v,a),-var(v,b)])
            if not 1<=v<=k:
                for ban in combinations(colors,min(3,len(N))-1):
                    sol.add_clause([var(u,c) for u in N for c in colors if c not in ban])
        t=[r for r in product((1,2,3),repeat=k) if r[0]==2 and r[-1]==1 and all(a!=b for a,b in zip(r,r[1:]))]
        return sum(not sol.solve(assumptions=[var(0,0)]+[var(j+1,c) for j,c in enumerate(r)]) for r in t)
cases=bad=0
for k in (4,5):
    for l in (1,2,3):
        for w in product(symbols,repeat=l):
            for sm in range(1<<(k-1)):
                b=direct(k,w,sm)
                x=F
                for c in w: x=step(x,mats[symbols.index(c)])
                if x&accept: assert not b
                cases+=1; bad+=b
print("direct graph SAT instances, rejected wheel trace instances",cases,bad,
      "seconds",round(time.monotonic()-start,2))
```
