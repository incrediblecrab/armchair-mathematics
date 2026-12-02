```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, lcm, prod
import numpy as np
from scipy.optimize import linprog
from scipy.linalg import qr

def nested(a,b):
    cap = (a,b-a,15-b)
    R = {}
    for u in product(*(range(c+1) for c in cap)):
        i,j,k = (c-v for c,v in zip(cap,u))
        R[u] = sum(u)-3+min(3,2+k,1+j+k,i+j+k)
    H = {}
    for u in sorted(R,key=R.get,reverse=True):
        if any(R[u[:j]+(u[j]+1,)+u[j+1:]]==R[u] for j in range(3) if u[j]<cap[j]):
            continue
        d = 12-R[u]
        h = [0]*d+[(-1)**d]
        for v,hv in H.items():
            if all(i<=j for i,j in zip(u,v)):
                g = R[v]-R[u]
                m = -(-1)**g*prod(comb(c-i,j-i) for c,i,j in zip(cap,u,v))
                for j,t in enumerate(hv):
                    for z in range(g+1):
                        h[j+z] += m*t
        H[u] = h
    assert len(h)==13 and h[-1]==0 and h[:-1]==h[:-1][::-1]
    G = []
    for j in range(6):
        G.append(h[j]-sum(G[i]*comb(11-2*i,j-i) for i in range(j)))
    return G

def signed(g):
    return (g[0],)+tuple((-1)**i*sum((-1)**j*q**(5-j)*x for j,x in enumerate(g))
                         for i,q in enumerate((400,30,6,1),1))+(g[5],)

C = {}
for a in range(1,14):
    for b in range(a+1,15):
        s = (a,)+(1,)*(15-a)
        ell = b-a+1
        f = Counter((s[i],b) for i in range(ell))
        for i,j in combinations(range(len(s)),2):
            if j>=ell:
                f[s[i],s[i]+s[j]] += 1
                f[s[j],s[i]+s[j]] += 1
        m = f.pop((a,b))
        g = nested(a,b)
        C[a,b] = tuple(Fraction(x-sum(z*C[v][j] for v,z in f.items()),m)
                       for j,x in enumerate(g))
D = lcm(*(x.denominator for v in C.values() for x in v))
W = {k:signed(tuple(int(x*D) for x in v)) for k,v in C.items()}
assert D==360360

def div(v):
    assert not any(x%D for x in v)
    return tuple(x//D for x in v)

def parts(n,lo=1):
    if n==0:
        yield ()
    for i in range(lo,n+1):
        for t in parts(n-i,i):
            yield (i,)+t

def pairweights(s):
    f = Counter()
    for x,y in combinations(s,2):
        f[x,x+y] += 1
        f[y,x+y] += 1
    return tuple(sum(m*W[key][j] for key,m in f.items()) for j in range(6))

def types(s):
    h = Counter(s)
    for t in product(*(range(m+1) for m in h.values())):
        yield tuple(x for x,m in zip(h,t) for _ in range(m))

def remove(s,t):
    h = Counter(s)-Counter(t)
    return tuple(h.elements())

def loss(t):
    p = pairweights(t)
    b = sum(t)
    return div(tuple(p[j]-sum(W[x,b][j] for x in t) for j in range(6)))

zero = (0,)*6
def exact_small(inside,out,l,weights):
    # For each point on the fixed line, choose disjoint subsets of outside
    # points to join to it. Between such choices only outside pairs conflict.
    m = len(out)
    P = {e:1<<i for i,e in enumerate(combinations(range(m),2))}
    subsets = []
    for size in range(2,min(m,l)+1):
        for I in combinations(range(m),size):
            subsets.append((tuple(out[i] for i in I),sum(1<<i for i in I),
                            sum(P[e] for e in combinations(I,2))))
    dp = {0:zero}
    def update(opts):
        nonlocal dp
        res = dp.copy()
        for u,gu in dp.items():
            for v,gv in opts:
                if not u&v:
                    w = u|v
                    h = res.get(w,zero)
                    res[w] = tuple(max(x,y+z) for x,y,z in zip(h,gu,gv))
        dp = res
    for a in inside:
        opts = [(0,0,zero)]
        for t,b,p in subsets:
            if len(t)+1>l:
                continue
            g = weights[tuple(sorted(t+(a,)))]
            opts += [(c|b,d|p,tuple(x+y for x,y in zip(h,g)))
                     for c,d,h in opts if not c&b]
        update([(p,g) for _,p,g in opts if p])
    for t,b,p in subsets:
        if len(t)>=3:
            update([(p,weights[t])])
    return tuple(max(h[j] for h in dp.values()) for j in range(6))

def relaxation(inside,out,weights):
    # Pair capacities split by class size AND membership in the fixed line.
    l = len(inside)
    pool = tuple(-x for x in inside)+out
    def pairs(t):
        return Counter(tuple(sorted(e)) for e in combinations(t,2))
    caps = pairs(pool)
    keys = [e for e in caps if e[1]>0]
    A,B = [],[]
    for t in types(out):
        if not 2<=len(t)<=l:
            continue
        for a in (0,*set(inside)):
            if not 3<=len(t)+bool(a)<=l:
                continue
            p = pairs(t+((-a,) if a else ()))
            A.append(tuple(p[e] for e in keys))
            B.append(weights[tuple(sorted(t+((a,) if a else ())))])
    return A,B,tuple(caps[e] for e in keys)

def dual_bound(A,cap,values,target):
    if not values or max(values)<=0:
        return 0
    # Every candidate-price vector is checked with exact arithmetic.
    A1,v = zip(*[(row,x) for row,x in zip(A,values) if x>0])
    def checked(prices):
        y = [max(0,t) for t in prices]
        for a,w in zip(A1,v):
            gap = w-sum(p*q for p,q in zip(a,y) if p)
            if gap>0:
                i = min((i for i,z in enumerate(a) if z),key=lambda i:Fraction(cap[i],a[i]))
                y[i] += Fraction(gap,a[i])
        return int(sum(c*z for c,z in zip(cap,y)))
    arr = np.array(A1,dtype=float)
    scale = max(v)
    res = linprog(-np.array(v)/scale,A_ub=arr.T,b_ub=cap,bounds=(0,None),method="highs")
    assert res.success
    y = -res.ineqlin.marginals
    ub = checked([int(round(z*scale)) for z in y])
    if ub<=target or ub>target+max(1000,scale//10**8):
        return ub
    I = np.where(y>1e-10)[0]
    tight = np.where(abs(arr@ y -np.array(v)/scale)<1e-8)[0]
    if len(I) and len(tight)>=len(I):
        from sympy import Matrix
        _,_,perm = qr(arr[np.ix_(tight,I)].T,pivoting=True,mode="economic")
        J = tight[perm[:len(I)]]
        a = Matrix([[A1[i][j] for j in I] for i in J])
        if a.det()!=0:
            sol = a.inv()*Matrix([v[i] for i in J])
            vals = [0]*len(cap)
            for i,z in zip(I,sol):
                vals[i] = Fraction(int(z.p),int(z.q))
            ub = min(ub,checked(vals))
    return ub

stats = Counter()
lowest = [None]*6
unknown = Counter()
examples = []
for s in parts(15):
    k = len(s)
    if k<3:
        continue
    base = div(pairweights(s))
    weights = {t:loss(t) for t in types(s) if 3<=len(t)<k}
    best = [max([0]+[v[j] for v in weights.values()]) for j in range(6)]
    for t,v in weights.items():
        out = remove(s,t)
        if len(out)<=4:
            z = exact_small(t,out,len(t),weights)
            best = [max(b,x+y) for b,x,y in zip(best,v,z)]
    upper = best.copy()
    for t,v in weights.items():
        out = remove(s,t)
        if len(out)<=4:
            continue
        A,B,cap = relaxation(t,out,weights)
        for j in range(6):
            ub = dual_bound(A,cap,[z[j] for z in B],best[j]-v[j])+v[j]
            upper[j] = max(upper[j],ub)
            if ub>best[j]:
                stats["branches",j] += 1
                unknown[k,len(t)] += 1
                if len(examples)<12:
                    examples.append((s,t,j,ub-best[j]))
    stats["n"] += 1
    stats["all exact"] += (best==upper)
    stats["all positive"] += all(b>u for b,u in zip(base,upper))
    for j in range(6):
        stats["exact",j] += (best[j]==upper[j])
        stats["positive",j] += (base[j]>upper[j])
        item = (base[j]-upper[j],s,base[j]-best[j])
        if lowest[j] is None or item<lowest[j]:
            lowest[j] = item
print("partitions / all exact / all signs strict:",stats["n"],stats["all exact"],stats["all positive"])
for j in range(6):
    print(j,"exact / strict / LP branches needing branching:",stats["exact",j],stats["positive",j],
          stats["branches",j],"lowest bound, partition, attained margin:",lowest[j])
print("unresolved by (classes,longest length):",sorted(unknown.items()))
print("first unresolved branches:",examples)
```
