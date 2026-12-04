```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import lcm
import time
import numpy as np
from scipy.optimize import linprog

def rot(d,s=1):
    return 3*(d//3)+(d+s)%3

def canon(P):
    best = None
    for root in range(len(P)):
        for s in (1,-1):
            order = [root,rot(root,s),rot(root,-s)]
            label = {d:i for i,d in enumerate(order)}
            code = []
            for d in order:
                e = P[d]
                if e not in label:
                    for z in (e,rot(e,s),rot(e,-s)):
                        label[z] = len(order)
                        order.append(z)
                code.append(label[e])
            t = tuple(code)
            if best is None or t<best:
                best = t
    return best

def faces(P):
    used,out = set(),[]
    for d in range(len(P)):
        if d in used:
            continue
        C = []
        while d not in used:
            used.add(d)
            C.append(d)
            d = rot(P[d])
        out.append(C)
    return out

def ear(P,a,b):
    n = len(P)
    q = list(P)+[-1]*6
    pairs = [(n+1,n+4),(a,n)]
    if a==b:
        pairs += [(n+2,n+3),(n+5,P[a])]
    else:
        pairs += [(n+2,P[a]),(b,n+3),(n+5,P[b])]
    for u,v in pairs:
        q[u],q[v] = v,u
    return canon(q)

def data(P):
    F = faces(P)
    owner = {d:i for i,C in enumerate(F) for d in C}
    darts = [d for d,e in enumerate(P) if d<e]
    E = [(d//3,P[d]//3) for d in darts]
    D = [(owner[d],owner[P[d]]) for d in darts]
    def pm(S):
        if not S:
            yield 0
            return
        u = (S & -S).bit_length()-1
        for j,(a,b) in enumerate(D):
            if a==u or b==u:
                v = a^b^u
                if S>>v&1:
                    for m in pm(S^(1<<u)^(1<<v)):
                        yield m | (1<<j)
    M = tuple(pm((1<<len(F))-1))
    T = [sum(1<<j for j,(u,v) in enumerate(D) if u in t and v in t)
         for t in combinations(range(len(F)),3)]
    R = [m | sum(1<<(len(E)+i) for i,t in enumerate(T) if not m&t) for m in M]
    return E,D,M,R

def residual(E,M,R,g):
    seen = set()
    for I in combinations(range(len(M)),g):
        once = twice = 0
        for i in I:
            twice |= once & R[i]
            once |= R[i]
        if all(r & ~twice for r in R):
            L = tuple(sum((M[i]>>e)&1 for i in I) for e in range(len(E)))
            if L not in seen:
                seen.add(L)
                yield L

def key(E,L):
    n = 1+max(max(e) for e in E)
    parent = list(range(n))
    def root(u):
        while parent[u]!=u:
            u = parent[u]
        return u
    for (u,v),h in zip(E,L):
        if not h:
            parent[root(u)] = root(v)
    paths = {}
    loop = 0
    def add(u,v,h):
        nonlocal loop
        if u==v:
            if h%2:
                loop = min(loop or h,h)
        else:
            t = (min(u,v),max(u,v),h%2)
            paths[t] = min(paths.get(t,h),h)
    for (u,v),h in zip(E,L):
        if h:
            add(root(u),root(v),h)
    while True:
        inc = defaultdict(list)
        for t in paths:
            u,v,_ = t
            inc[u].append(t)
            inc[v].append(t)
        z = next((v for v in inc if len(inc[v])<=2),None)
        if z is None:
            break
        ends = [(t[0]^t[1]^z,paths.pop(t)) for t in inc[z]]
        if len(ends)==2:
            (a,h),(b,l) = ends
            add(a,b,h+l)
    if not paths:
        return loop,()
    adj = defaultdict(list)
    for (u,v,_),h in paths.items():
        adj[u].append((v,h))
        adj[v].append((u,h))
    def label(cells):
        while True:
            part = {u:i for i,C in enumerate(cells) for u in C}
            out = []
            for C in cells:
                bins = defaultdict(list)
                for u in C:
                    sig = tuple(sorted((part[v],h) for v,h in adj[u]))
                    bins[sig].append(u)
                out.extend(bins[s] for s in sorted(bins))
            if len(out)==len(cells):
                break
            cells = out
        if len(cells)==len(adj):
            return tuple(sorted((min(part[u],part[v]),max(part[u],part[v]),h)
                                for (u,v,_),h in paths.items()))
        k = min((len(C),i) for i,C in enumerate(cells) if len(C)>1)[1]
        C = cells[k]
        return min(label(cells[:k]+[[v],[w for w in C if w!=v]]+cells[k+1:])
                   for v in C)
    return loop,label([list(adj)])

def opt(K):
    loop,E = K
    if not E:
        return Q(2*loop,loop-1) if loop else Q(2)
    n = 1+max(v for u,v,h in E)
    mm = np.arange(1<<n)
    for u,v,h in E:
        if h==1:
            mm = mm[~(((mm>>u)&(mm>>v)&1).astype(bool))]
    N = len(mm)
    bits = (mm[np.newaxis,:] >> np.arange(n)[:,None]) & 1
    eq = np.zeros((n+1,N+1),dtype=int)
    eq[:n,:N] = bits
    eq[n,:N] = 1
    eq[n,N] = -1
    b = [1]*n+[0]
    H = [(u,v,h) for u,v,h in E if h!=1]
    ub = np.zeros((len(H)+1,N+1),dtype=int)
    rhs = []
    for i,(u,v,h) in enumerate(H):
        s = h//2
        ub[i,:N] = (1 if h%2 else -1)*bits[u]*bits[v]
        ub[i,N] = -s
        rhs.append(-2*s-int(h%2==0))
    ub[-1,N] = -max(1,loop//2)
    rhs.append(-loop if loop else -2)
    obj = [0]*N+[1]
    sol = linprog(obj,A_eq=eq,b_eq=b,A_ub=ub,b_ub=rhs,bounds=(0,None),method="highs")
    assert sol.success,sol.message
    def scaled(vec):
        v = [Q(float(a)).limit_denominator(100000) for a in vec]
        d = lcm(*(x.denominator for x in v))
        return d,np.array([int(d*x) for x in v],dtype=object)
    t,x = scaled(sol.x)
    d,y = scaled([*sol.eqlin.marginals,*sol.ineqlin.marginals])
    assert min(x)>=0 and list(eq@x)==[t*v for v in b]
    assert all(z<=t*v for z,v in zip(ub@x,rhs))
    assert max(y[n+1:])<=0
    z = eq.T@y[:n+1]+ub.T@y[n+1:]
    assert all(a<=d*v for a,v in zip(z,obj))
    value = Q(int(x[-1]),t)
    assert Q(sum(int(a)*v for a,v in zip(y,b+rhs)),d)==value
    return value

start = time.monotonic()
Pset = [canon((3,5,4,0,2,1))]
for f in range(4,9):
    Pset = sorted({ear(P,a,b) for P in Pset for C in faces(P)
                   for a,b in combinations_with_replacement(C,2)})
B = list(map(data,Pset))
assert len(B)==291
for g in (5,7,9):
    counts,ex = Counter(),{}
    for j,(E,D,M,R) in enumerate(B):
        for L in residual(E,M,R,g):
            K = key(E,L)
            counts[K] += 1
            if K not in ex:
                ex[K] = (j,L)
    hist = Counter()
    best,j0,L0 = Q(0),None,None
    for K,mult in counts.items():
        val = opt(K)
        hist[val] += mult
        if val>best:
            best,(j0,L0) = val,ex[K]
    k = (g-3)//2
    print("g, residuals, LPs, exact optima with multiplicities:",g,sum(counts.values()),
          len(counts),[(str(q),hist[q]) for q in sorted(hist)],flush=True)
    print("max, excess of 1/(chi_f-2) over k, maximizing core and lengths:",
          str(best),str(1/(best-2)-k),j0,L0,"elapsed",round(time.monotonic()-start,1),flush=True)

# Look for a sharp, but not violating, example after lifting the g=9 maximum.
E,D,M,R = B[j0]
assert min(L0)>0
def alpha_positive(E,L):
    n = 1+max(max(e) for e in E)
    mx = 0
    for m in range(1<<n):
        val = m.bit_count()
        for (u,v),h in zip(E,L):
            a,b = (m>>u)&1,(m>>v)&1
            if h==1 and a and b:
                break
            val += max(0,(h-a-b)//2)
        else:
            mx = max(mx,val)
    return mx

res = Counter()
first = None
for m in M:
    L = tuple(h+2*((m>>i)&1) for i,h in enumerate(L0))
    A = alpha_positive(E,L)
    W = 12+sum(h-1 for h in L)
    val = opt(key(E,L))
    assert Q(W,A)<=val<=2+1/(1+1/(best-2))
    res[val,A] += 1
    if first is None or val>first[0]:
        first = val,W,A,E,L
print("doubled-matching lifts of the representative; (chi_f,alpha):counts",
      [(str(v),a,c) for (v,a),c in sorted(res.items())])
print("max lifted example: chi_f, W, A, primal edges, lengths:",first)
```
