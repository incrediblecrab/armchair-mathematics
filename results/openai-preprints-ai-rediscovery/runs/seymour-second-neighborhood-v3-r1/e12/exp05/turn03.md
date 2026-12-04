```python
from itertools import product, combinations
from functools import reduce
from operator import or_
from fractions import Fraction as F
from math import lcm
import random
import numpy as np
from scipy.optimize import linprog

# Four independent Z/6 layers. Each unordered pair has its own finite domain
# of (forward,reverse) offset-mask pairs, all with the same two degrees.
rng = random.Random(40219)
n, g = 4, 6
I = range(n)
edges = list(combinations(I, 2))
pc = int.bit_count
bits = [[k for k in range(g) if a >> k & 1] for a in range(1 << g)]
def mask(xs):
    return reduce(or_, (1 << x for x in xs), 0)
neg = [mask((-k) % g for k in bits[a]) for a in range(1 << g)]
SS = [[mask((s+t) % g for s in bits[a] for t in bits[b])
       for b in range(1 << g)] for a in range(1 << g)]
pool = {}
for a in range(1 << g):
    for b in range(1 << g):
        if not (a & neg[b]):
            pool.setdefault((pc(a),pc(b)), []).append((a,b))

def sample(trial):
    box = {}
    for e in edges:
        p = rng.random()
        if p < .33: deg = (1,1)
        elif p < .58: deg = (2,1)
        elif p < .68: deg = (2,2)
        elif p < .78: deg = (3,1)
        elif p < .88: deg = (2,0)
        elif p < .95: deg = (1,0)
        else: deg = (3,2)
        if rng.randrange(2): deg = deg[::-1]
        opts = pool[deg]
        m = rng.choice((1,1,2,2,3,5,9)) if trial % 2 else rng.choice((2,3,5,8,13))
        box[e] = sorted(rng.sample(opts, min(m,len(opts))))
    return box

def unions(domains):
    s = {0}
    for t in domains:
        s = {u|v for u in s for v in t}
    return s

def data(box):
    A = {(i,j): sorted({p[0] for p in vs}) for (i,j),vs in box.items()}
    A.update({(j,i): sorted({p[1] for p in vs}) for (i,j),vs in box.items()})
    deg = {(i,j): pc(vs[0]) for (i,j),vs in A.items()}
    lo, hi = np.zeros((n,n),int), np.zeros((n,n),int)
    others = {}
    for i,l in product(I,repeat=2):
        terms = {}
        if i != l: terms[l] = A[i,l]
        for k in I:
            if k in (i,l): continue
            if i == l:
                terms[k] = {SS[a][b] for a,b in box[min(i,k),max(i,k)]}
            else:
                terms[k] = {SS[a][b] for a,b in product(A[i,k],A[k,l])}
        sizes = [pc(u) for u in unions(terms.values())]
        hi[i,l] = 2*deg.get((i,l),0)-min(sizes)
        lo[i,l] = 2*deg.get((i,l),0)-max(sizes)
        for k in terms:
            others[i,k,l] = unions(vs for d,vs in terms.items() if d != k)
    return A,deg,lo,hi,others

def cuts(box,A,deg,others):
    rows = []
    for (i,d),nd in deg.items():
        for h in range(1,1 << nd):
            def rem(a):
                return a ^ mask(t for k,t in enumerate(bits[a]) if h >> k & 1)
            loss = []
            for l in I:
                if d == l:
                    parts = [(a,rem(a)) for a in A[i,d]]
                else:
                    if i == l:
                        pairs = box[min(i,d),max(i,d)]
                        if i>d: pairs = [(b,a) for a,b in pairs]
                    else: pairs = product(A[i,d],A[d,l])
                    parts = [(SS[a][b], SS[rem(a)][b]) for a,b in pairs]
                loss.append(min(pc(old & ~(new|ext)) for old,new in parts
                                for ext in others[i,d,l]))
            rows.append((i,d,h,loss))
    return rows

def syscol(lo,hi,rows,k):
    system = []
    for i in I:
        system += [(f"lo{i}", list(lo[i]), int(i==k)),
                   (f"hi{i}", list(-hi[i]), -int(i==k))]
    for i,d,h,L in rows:
        v = list(L)
        v[d] -= 2*pc(h)
        system.append(((i,d,h),v,-int(i==k)))
    return system

def lp(sys):
    H = np.array([s[1] for s in sys])
    b = np.array([s[2] for s in sys])
    res = linprog(np.ones(n),A_ub=H,b_ub=b,bounds=(0,None),method="highs")
    return res,H,b

def exact_feasible(sys,res):
    x = [F(float(z)).limit_denominator(100000) for z in res.x]
    if min(x)>=0 and all(sum(int(a)*t for a,t in zip(v,x))<=int(b) for _,v,b in sys):
        return [str(z) for z in x]

def exact_farkas(sys,H,b):
    # lambda H >= 0, lambda b <= -1: infeasible for B[:,k] >= 0.
    m = len(b)
    r = linprog(np.ones(m),A_ub=np.vstack((-H.T,b)),b_ub=[0]*n+[-1],
                bounds=(0,None),method="highs")
    if not r.success: return None
    y = [F(float(z)).limit_denominator(100000) for z in r.x]
    den = lcm(*(z.denominator for z in y))
    y = [int(z*den) for z in y]
    v = [sum(t*int(e[1][j]) for t,e in zip(y,sys)) for j in I]
    rhs = sum(t*int(e[2]) for t,e in zip(y,sys))
    if min(y)>=0 and min(v)>=0 and rhs<0:
        return ([(t,e) for t,e in zip(y,sys) if t],v,rhs)

counts = [0]*5
for it in range(1500):
    box = sample(it)
    A,deg,lo,hi,others = data(box)
    if np.any(hi.max(axis=1)<=0): continue
    counts[0]+=1
    base = [syscol(lo,hi,[],k) for k in I]
    if not all(lp(s)[0].success for s in base): continue
    counts[1]+=1
    rows = cuts(box,A,deg,others)
    lights = [d for d in I if all(sum(L)<2*pc(h) for i,j,h,L in rows if j==d)]
    if not lights: continue
    counts[2]+=1
    singleton = [row for row in rows if pc(row[2])==1]
    old = []
    for k in I:
        s = syscol(lo,hi,singleton,k)
        r,_,_ = lp(s)
        if not r.success: break
        sol = exact_feasible(s,r)
        if sol is None: break
        old.append(sol)
    if len(old)!=n: continue
    counts[3]+=1
    for k in I:
        s = syscol(lo,hi,rows,k)
        r,H,b = lp(s)
        if r.status != 2: continue
        cert = exact_farkas(s,H,b)
        if cert:
            counts[4]+=1
            print("trial",it,"box",box,"assignments",np.prod([len(v) for v in box.values()]))
            print("degree",[[deg.get((i,j),0) for j in I] for i in I])
            print("lo",lo.tolist(),"hi",hi.tolist(),"light candidates",lights)
            print("singleton LP exact feasible columns",old)
            print("failed column",k,"integer Farkas certificate",cert)
            break
    if counts[4]: break
print("counts (row, inverse, light, singleton, certified joint rejection)",counts)
```
