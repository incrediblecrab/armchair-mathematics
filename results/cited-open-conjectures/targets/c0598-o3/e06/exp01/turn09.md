```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from pysat.solvers import Solver

def bits(x):
    while x:
        b=x & -x
        yield b.bit_length()-1
        x^=b

# The eight-c core is C4[K2]. Chunk i has vertices 2i,2i+1.
# A third cop in the opposite chunk misses exactly these two vertices.
# Thus no playable guard pair can cover a whole chunk. Since D dominates,
# all guards touching a given chunk must be on the same side: otherwise
# the guard covering the other twin forms a dominating triple in Q.
g0=[sum(1<<j for j in range(8) if i!=j and
        (i//2-j//2)%4 != 2) for i in range(8)]
f=255

@lru_cache(None)
def covers(chunks):
    cols=[2*c+i for c in chunks for i in (0,1)]
    out=set()
    for m in range(2,len(cols)+1):
        for priv in combinations(cols,m):
            other=sorted(set(cols)-set(priv))
            permitted=[]
            for x in other:
                free=sum(1<<j for j,y in enumerate(priv) if y//2!=x//2)
                permitted.append([t for t in range(1,1<<m) if not t&~free])
            for cs in product(*permitted):
                T=[1<<x for x in priv]
                for x,t in zip(other,cs):
                    for j in bits(t):
                        T[j]|=1<<x
                if all(not (v & (v>>1) & 85) for v in T):
                    out.add(tuple(sorted(T)))
    return sorted(out)

def templates(left):
    right=tuple(sorted(set(range(4))-set(left)))
    transforms=[]
    for s in (-1,1):
        for b in range(4):
            cp=[(s*i+b)%4 for i in range(4)]
            target={cp[i] for i in left}
            if target not in (set(left),set(right)):
                continue
            for flips in range(16):
                p=[2*cp[i//2]+((i%2)^((flips>>(i//2))&1)) for i in range(8)]
                t=[sum(1<<p[x] for x in bits(v)) for v in range(256)]
                transforms.append((target!=set(left),t))
    seen=set()
    for a,b in product(covers(left),covers(right)):
        if (a,b) in seen:
            continue
        orb=set()
        for swap,t in transforms:
            c=tuple(sorted(t[x] for x in a))
            d=tuple(sorted(t[x] for x in b))
            orb.add((d,c) if swap else (c,d))
        seen.update(orb)
        yield a,b,len(orb)

def setup(a,b):
    g=g0[:]+[0]*(len(a)+len(b))
    A=list(range(8,8+len(a)))
    B=list(range(8+len(a),len(g)))
    for i,t in zip(A+B,a+b):
        g[i]=t
        for v in bits(t):
            g[v]|=1<<i
    for i,j in product(A,B):
        g[i]|=1<<j
        g[j]|=1<<i
    return g,list(combinations(A,2))+list(combinations(B,2))

def path(g):
    full=(1<<len(g))-1
    def dfs(p,av):
        v=p[-1]
        xs=g[v]&av
        if len(p)==5:
            if xs:
                return p+((xs&-xs).bit_length()-1,)
        else:
            for w in bits(xs):
                found=dfs(p+(w,),av & ~g[v])
                if found is not None:
                    return found
    for v in range(len(g)):
        found=dfs((v,),full ^ (1<<v))
        if found is not None:
            return found

def one_completion(a,b):
    g,E=setup(a,b)
    idx={e:i+1 for i,e in enumerate(E)}
    with Solver(name='g3') as sol:
        for i in idx.values():
            sol.add_clause([i,-i])
        while sol.solve():
            edges={i for i in sol.get_model() if i>0}
            h=g[:]
            for i in edges:
                x,y=E[i-1]
                h[x]|=1<<y
                h[y]|=1<<x
            p=path(h)
            if p is None:
                return h
            clause=[]
            for e in combinations(sorted(p),2):
                v=idx.get(e)
                if v is not None:
                    clause.append(-v if v in edges else v)
            sol.add_clause(clause)

for left in ((0,), (0,1), (0,2)):
    stats=Counter()
    first={}
    for a,b,w in templates(left):
        h=one_completion(a,b)
        tag=h is not None
        stats[tag,"orbits"]+=1
        stats[tag,"labelled"]+=w
        if tag and (len(a),len(b)) not in first:
            first[len(a),len(b)]=(a,b,h)
    print("C4[K2] chunks assigned to A",left,
          "minimal two-sided cover templates by existence of P6-free completion",
          sorted(stats.items()),"first feasible by cover sizes",first,flush=True)
```
