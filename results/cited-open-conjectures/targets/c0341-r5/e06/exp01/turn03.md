```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from fractions import Fraction as Q
from math import lcm
import numpy as np
from scipy.optimize import linprog

def rot(d,s=1):
    return 3*(d//3)+(d+s)%3

def canon(P):
    best = None
    for root in range(len(P)):
        for s in (1,-1):
            order = [root,rot(root,s),rot(root,-s)]
            label = [-1]*len(P)
            for i,d in enumerate(order):
                label[d] = i
            code = []
            for d in order:
                e = P[d]
                if label[e] < 0:
                    i = len(order)
                    a,b = rot(e,s),rot(e,-s)
                    label[e],label[a],label[b] = i,i+1,i+2
                    order.extend((e,a,b))
                code.append(label[e])
            t = tuple(code)
            if best is None or t < best:
                best = t
    return best

def faces(P):
    seen,F = set(),[]
    for d in range(len(P)):
        if d in seen:
            continue
        C = []
        while d not in seen:
            seen.add(d)
            C.append(d)
            d = rot(P[d])
        F.append(C)
    return F

def ear(P,a,b):
    n = len(P)
    q = list(P)+[-1]*6
    def join(u,v):
        q[u],q[v] = v,u
    join(n+1,n+4)
    join(a,n)
    if a==b:
        join(n+2,n+3)
        join(n+5,P[a])
    else:
        join(n+2,P[a])
        join(b,n+3)
        join(n+5,P[b])
    return canon(q)

def core(P):
    F = faces(P)
    owner = {d:i for i,C in enumerate(F) for d in C}
    ed = [d for d,e in enumerate(P) if d<e]
    E = [(d//3,P[d]//3) for d in ed]
    D = [(owner[d],owner[P[d]]) for d in ed]
    assert all(u!=v for u,v in D)
    adj = [[] for _ in F]
    for j,(u,v) in enumerate(D):
        adj[u].append((v,j))
        adj[v].append((u,j))
    def pm(S):
        if not S:
            yield 0
            return
        i = S & -S
        for v,j in adj[i.bit_length()-1]:
            if S>>v&1:
                for m in pm(S^i^(1<<v)):
                    yield m | (1<<j)
    M = tuple(pm((1<<len(F))-1))
    T = [sum(1<<j for j,(u,v) in enumerate(D) if u in t and v in t)
         for t in combinations(range(len(F)),3)] if len(F)>=6 else []
    R = [m | sum(1<<(len(E)+i) for i,t in enumerate(T) if not m&t) for m in M]
    return E,D,M,R

def residuals(C,f,g):
    E,D,M,R = C
    if g>2*f-5 or (g==2*f-5 and len(M)!=g):
        return 0,set()
    tested,ls = 0,set()
    for I in combinations(range(len(M)),g):
        tested += 1
        once = twice = 0
        for i in I:
            twice |= once & R[i]
            once |= R[i]
        if all(r & ~twice for r in R):
            L = tuple(sum((M[i]>>e)&1 for i in I) for e in range(len(E)))
            ls.add(L)
    return tested,ls

def branch_opt(E,L):
    n = 1+max(max(e) for e in E)
    N = 1<<n
    bits = (np.arange(N)[None,:] >> np.arange(n)[:,None]) & 1
    eq = np.zeros((n+1,N+1),dtype=int)
    eq[:n,:N] = bits
    eq[n,:N] = 1
    eq[n,N] = -1
    b = [1]*n+[0]
    ub = np.zeros((len(E)+1,N+1),dtype=int)
    rhs = []
    for i,((u,v),h) in enumerate(zip(E,L)):
        s = h//2
        ub[i,:N] = (1 if h%2 else -1)*bits[u]*bits[v]
        ub[i,N] = -s
        rhs.append(-2*s-int(h%2==0))
    ub[-1,N] = -1
    rhs.append(-2)
    obj = [0]*N+[1]
    sol = linprog(obj,A_eq=eq,b_eq=b,A_ub=ub,b_ub=rhs,bounds=(0,None),method="highs")
    assert sol.success,sol.message

    def integerize(vec):
        v = [Q(float(a)).limit_denominator(100000) for a in vec]
        d = lcm(*(x.denominator for x in v))
        return d,np.array([int(d*x) for x in v],dtype=object)
    t,x = integerize(sol.x)
    d,y = integerize(list(sol.eqlin.marginals)+list(sol.ineqlin.marginals))
    assert min(x)>=0 and list(eq@x)==[t*v for v in b]
    assert all(z<=t*v for z,v in zip(ub@x,rhs))
    assert max(y[n+1:])<=0
    z = eq.T@y[:n+1]+ub.T@y[n+1:]
    assert all(a<=d*v for a,v in zip(z,obj))
    opt = Q(int(x[-1]),t)
    assert Q(sum(int(a)*v for a,v in zip(y,b+rhs)),d)==opt
    return opt,t,[(i,int(v)) for i,v in enumerate(x[:-1]) if v]

Pset = [canon((3,5,4,0,2,1))]
for f in range(4,9):
    Pset = sorted({ear(P,a,b) for P in Pset for C in faces(P)
                   for a,b in combinations_with_replacement(C,2)})
    if f%2:
        continue
    B = list(map(core,Pset))
    assert len(B)=={4:2,6:14,8:291}[f]
    for g in ({4:(5,7),6:range(5,16,2),8:(5,7,9,11)}[f]):
        trials = nonempty = total = 0
        hist = Counter()
        top = None
        for j,C in enumerate(B):
            cnt,rows = residuals(C,f,g)
            trials += cnt
            nonempty += bool(rows)
            total += len(rows)
            if f<=6:
                for L in sorted(rows):
                    val,t,mass = branch_opt(C[0],L)
                    k = (g-3)//2
                    assert val<=Q(2*k+1,k)
                    hist[val] += 1
                    if top is None or val>top[0]:
                        top = val,j,C[0],L,t,mass
        print("f,g,matching subsets,unpeelables,cores:",f,g,trials,total,nonempty,flush=True)
        if hist:
            print("exact optima:",[(str(a),hist[a]) for a in sorted(hist)])
            print("maximum,core,primal edges,lengths,scale,branch masks with multiplicity:",top,flush=True)
```
