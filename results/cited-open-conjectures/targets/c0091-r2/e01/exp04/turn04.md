```python
from itertools import product, permutations, combinations
from functools import reduce
from math import prod
from collections import Counter
from pysat.solvers import Minisat22
import random, time

# Independent positive certificate: partition the actual permutations into
# Cartesian products, then remove only permutations with a checked colouring.
def certify(n):
    start = time.monotonic()
    C = range(4)
    U = [tuple(range(r,n,5)) for r in range(5)]
    E = [(i,j) for i in range(n) for j in range(n) if (j-i)%5 in (1,4)]
    ix = {e:k for k,e in enumerate(E)}
    ids = {}; pools = []; boxes = []
    order = [list(permutations(range(len(u)))) for u in U]
    D = list(map(len,order)); K = prod(D); full = (1<<K)-1
    stride = [prod(D[:r]) for r in range(5)]
    masks = []
    for r,d in enumerate(D):
        s = stride[r]
        tile = full//((1<<(s*d))-1)
        singles = [(((1<<s)-1)<<(s*i))*tile for i in range(d)]
        masks.append([sum(x for i,x in enumerate(singles) if a>>i&1) for a in range(1<<d)])
    for m in range(1<<n):
        # Target j belongs to source residue j-1 or j+1.
        T = [[] for _ in U]
        for j in range(n):
            T[(j+(1 if m>>j&1 else -1))%5].append(j)
        if any(len(u)!=len(t) for u,t in zip(U,T)): continue
        row = []
        for r,t in enumerate(T):
            key = (r,tuple(t))
            if key not in ids:
                ids[key] = len(pools)
                pools.append((r,tuple(sum(1<<ix[i,t[h]] for i,h in zip(U[r],a)) for a in order[r])))
            row.append(ids[key])
        boxes.append(tuple(row))
    def one(f,l):
        f.append(l); f.extend([-a,-b] for a,b in combinations(l,2))
    def v(b,i,c): return 1+4*(b*n+(i%n))+c
    bad3 = list(permutations(C,3))+[(c,c,c) for c in C]
    f = []
    for b in (0,1):
        for i in range(n):
            one(f,[v(b,i,c) for c in C])
            f.extend([-v(b,i,c),-v(b,i+1,c)] for c in C)
        f.extend([[v(b,-1,0)],[v(b,0,1)]])
    for k,(i,j) in enumerate(E):
        q = 8*n+1+k
        f.extend([-q,-v(0,i,c),-v(1,j,c)] for c in C)
        for b,h,l in ((0,i,j),(1,j,i)):
            f.extend([-q,-v(b,h-1,a),-v(b,h+1,c),-v(1-b,l,d)] for a,c,d in bad3)
    sol = Minisat22(bootstrap_with=f)
    def witness(req):
        if not sol.solve(assumptions=[8*n+1+k for k in range(len(E)) if req>>k&1]):
            return None
        m=set(sol.get_model())
        return tuple(tuple(next(c for c in C if v(b,i,c) in m) for i in range(n)) for b in (0,1))
    def forbidden(w):
        A,B=w
        assert A[-1]==B[-1] and A[0]==B[0]
        assert all(t[i-1]!=t[i] for t in w for i in range(n))
        return sum(1<<k for k,(i,j) in enumerate(E) if A[i]==B[j]
                   or len({A[i-1],A[(i+1)%n],B[j]})!=2
                   or len({B[j-1],B[(j+1)%n],A[i]})!=2)
    seen=set(); lib=[]
    def record(w):
        bad=forbidden(w)
        if bad in seen: return
        seen.add(bad)
        lib.append(tuple(masks[r][sum(1<<i for i,a in enumerate(opts) if not a&bad)]
                         for r,opts in pools))
    def add(w):
        A,B=w
        # Always recheck transformed witnesses; cyclic shifts need not
        # preserve the admissible-edge set when 5 does not divide n.
        for h in range(n):
            for d in (-1,1):
                if A[h]!=B[h] or A[(h-d)%n]!=B[(h-d)%n]: continue
                a=tuple(A[(h+i*d)%n] for i in range(n))
                b=tuple(B[(h+i*d)%n] for i in range(n))
                record((a,b)); record((b,a))
    def coverage(box,t):
        i,j,k,l,m=box
        return t[i]&t[j]&t[k]&t[l]&t[m]
    whole=0
    for box in boxes:
        req=reduce(int.__or__,(a for h in box for a in pools[h][1]),0)
        w=witness(req)
        if w is not None:
            assert not forbidden(w)&req
            whole+=1; add(w)
    print("n",n,"boxes",len(boxes),"per box",K,"whole-box witnesses",whole,
          "initial templates",len(lib),flush=True)
    total=0; extra=0; rng=random.Random(9515)
    for box in boxes:
        rem=full; j=0
        while rem:
            while j<len(lib) and rem:
                rem &= ~coverage(box,lib[j]); j+=1
            if not rem: break
            h=(rem&-rem).bit_length()-1
            req=reduce(int.__or__,(pools[k][1][h//stride[r]%D[r]] for r,k in enumerate(box)),0)
            assert req.bit_count()==n
            w=witness(req)
            if w is None:
                print("NO COMMON SEAM",tuple(y for k,(x,y) in enumerate(E) if req>>k&1),flush=True)
                sol.delete(); return
            bad=forbidden(w); assert not bad&req
            qset=((1<<len(E))-1)^bad
            tries=[k for k in range(len(E)) if bad>>k&1]; rng.shuffle(tries)
            for k in tries:
                if not bad>>k&1: continue
                z=witness(qset|(1<<k))
                if z is not None:
                    w=z; bad=forbidden(w); assert not bad & (qset|(1<<k))
                    qset=((1<<len(E))-1)^bad
            add(w); extra+=1
            assert any(coverage(box,t)>>h&1 for t in lib[j:])
        total+=K
    print("verified",total,"uncovered",0,"extra seed witnesses",extra,
          "distinct forbidden masks",len(lib),"seconds",round(time.monotonic()-start,1),flush=True)
    sol.delete()
for n in (7,8,10,15): certify(n)
```
