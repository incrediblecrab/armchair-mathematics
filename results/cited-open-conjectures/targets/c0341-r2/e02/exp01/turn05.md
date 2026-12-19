```python
from itertools import permutations
from functools import reduce
from fractions import Fraction as F
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog

# Quantify the slack of the all-k test: maximize K at surplus z on
# each finite ray, then minimize (K-(h+2z))/z over the entire cone.
def core(name):
    if name == "K4":
        E = [(i,j) for i in range(4) for j in range(i+1,4)]
    elif name == "prism":
        E = [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]
    else:
        r = int(name[1:])
        E = [(0,i+1) for i in range(r)] + [(i+1,1+(i+1)%r) for i in range(r)]
    E = sorted(tuple(sorted(e)) for e in E)
    n = 1+max(max(e) for e in E)
    m = len(E)
    aut = []
    for q in permutations(range(n)):
        f = [tuple(sorted((q[u],q[v]))) for u,v in E]
        if all(e in E for e in f):
            aut.append(tuple(E.index(e) for e in f))
    reps, seen = [], set()
    for p in range(1<<m):
        if p not in seen:
            reps.append(p)
            seen.update(sum(((p>>i)&1)<<a[i] for i in range(m)) for a in aut)
    assert len(seen) == 1<<m
    cycles = []
    for mask in range(1,1<<m):
        I = tuple(i for i in range(m) if mask>>i & 1)
        if not 3 <= len(I) <= n:
            continue
        adj = [[] for _ in range(n)]
        for i in I:
            u,v = E[i]
            adj[u].append(v)
            adj[v].append(u)
        if any(len(a) not in (0,2) for a in adj):
            continue
        stack = [E[I[0]][0]]
        hit = set(stack)
        while stack:
            for v in adj[stack.pop()]:
                if v not in hit:
                    hit.add(v)
                    stack.append(v)
        if len(hit) == len(I):
            cycles.append((mask,I))
    return n,E,reps,sorted(cycles,key=lambda c:(len(c[1]),c[1]))

def cone(m,odd,base):
    D = m+2
    R = [(tuple(int(i==j) for i in range(D)), ((1<<D)-1) ^ (1<<j)) for j in range(D)]
    for j,I in enumerate(odd,D):
        c = sum(base[i] for i in I)-7
        val = [sum(v[i] for i in I)-2*v[m]+c*v[-1] for v,_ in R]
        neg = [i for i,t in enumerate(val) if t<0]
        if not neg:
            continue
        pos = [i for i,t in enumerate(val) if t>0]
        nxt = [(v, a | ((1<<j) if val[i]==0 else 0))
               for i,(v,a) in enumerate(R) if val[i]>=0]
        on = [0]*j
        for i,(_,a) in enumerate(R):
            while a:
                b = a & -a
                on[b.bit_length()-1] |= 1<<i
                a ^= b
        full = (1<<len(R))-1
        for i in pos:
            u,au = R[i]
            for t in neg:
                v,av = R[t]
                a = common = au & av
                if a.bit_count()<D-2:
                    continue
                other = full ^ (1<<i) ^ (1<<t)
                while a and other:
                    b = a & -a
                    other &= on[b.bit_length()-1]
                    a ^= b
                if not other:
                    w = tuple(val[i]*y-val[t]*x for x,y in zip(u,v))
                    g = reduce(gcd,w)
                    nxt.append((tuple(x//g for x in w),common | (1<<j)))
        R = nxt
    return [v for v,a in R]

def integers(vec):
    f = [F(float(x)).limit_denominator(10**6) for x in vec]
    den = lcm(*(x.denominator for x in f))
    return np.array([int(x*den) for x in f], dtype=object), den

for name in ("K4","prism","W4","W5"):
    n,E,reps,C = core(name)
    m = len(E)
    V = (np.arange(1<<n)[None,:] >> np.arange(n)[:,None]) & 1
    A = np.column_stack((np.vstack((np.ones(1<<n,dtype=int),V)), [-2]+[-1]*n))
    c = np.array([0]*(1<<n)+[-1])
    worst = None
    witness = None
    ties = integral_ties = finite = 0
    for p in reps:
        parity = [(p>>i)&1 for i in range(m)]
        base = [2-b for b in parity]
        odd = [I for mask,I in C if (mask&p).bit_count()%2]
        if not odd:
            continue  # Bipartite for every permitted choice of lengths.
        B = np.array([V[u]^V[v]^b for (u,v),b in zip(E,parity)])
        D = np.column_stack((B,np.zeros(m,dtype=int)))
        for v in cone(m,odd,base):
            *d,h,z = v
            if z == 0:
                assert np.any(np.all(2*h*B<=np.array(d)[:,None],axis=0))
                continue
            finite += 1
            L = [x+z*y for x,y in zip(d,base)]
            rhs = [z]+[0]*n
            res = linprog(c,A_eq=A,b_eq=rhs,A_ub=D,b_ub=L,bounds=(0,None),method="highs-ds")
            assert res.success, res.message
            w,wd = integers(res.x)
            assert all(w>=0) and list(A@w)==[x*wd for x in rhs]
            assert all(x<=y*wd for x,y in zip(D@w,L))
            dual,dd = integers(list(res.eqlin.marginals)+list(res.ineqlin.marginals))
            y,s = dual[:n+1],dual[n+1:]
            assert all(s<=0) and all(A.T@y+D.T@s <= dd*c)
            assert dd*int(c@w) == wd*(sum(a*b for a,b in zip(rhs,y))+sum(a*b for a,b in zip(L,s)))
            K = F(int(w[-1]),wd)
            slack = (K-h-2*z)/z
            if worst is None or slack < worst:
                worst = slack
                witness = None
                ties = integral_ties = 0
            if slack == worst:
                ties += 1
                valid = h%z == 0 and all(x%(2*z)==0 for x in d)
                integral_ties += int(valid)
                lens = tuple(F(x,z) for x in L)
                k = F(h,z)+2
                key = (not valid,k,sum(lens),lens)
                if witness is None or key < witness[0]:
                    witness = (key,p,lens,k,K/z,(2*K+z)/K)
    print(name,"nonbipartite finite rays",finite,"minimum additional marginal",str(worst),
          "minimizing rays",ties,"of them actual integral parameters",integral_ties,
          "edge order",E,flush=True)
    _,p,L,k,K,ratio = witness
    print("  preferred minimizer: parity",p,"lengths",list(map(str,L)),
          "k",str(k),"best normalized marginal",str(K),"ratio",str(ratio),flush=True)
```
