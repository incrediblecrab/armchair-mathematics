```python
from itertools import product
from random import Random
from fractions import Fraction
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Test a possible strengthening of the clean-head argument:
# do unit gaps off d and clean-head weight >= hole weight + 1 already
# force a repair deleting d and a clean head? The gap at d is NOT assumed.
rng = Random(1401)

def bits(S):
    while S:
        a = S & -S
        yield a.bit_length() - 1
        S -= a

def union(F, S):
    T = 0
    for i in bits(S):
        T |= F[i]
    return T

def graphs(n, exhaustive):
    m = n-1
    pairs = [(i,j) for i in range(1,n) for j in range(i+1,n)]
    def construct(o,p,states):
        f = [sum(1 << i for i in range(1,o+1))] + [
            int(o < i <= o+p) for i in range(1,n)]
        for (i,j),q in zip(pairs,states):
            if q == 1: f[i] |= 1<<j
            if q == 2: f[j] |= 1<<i
        return f
    if exhaustive:
        for o in range(1,m):
            for p in range(1,m-o+1):
                for states in product(range(3), repeat=len(pairs)):
                    yield construct(o,p,states)
    else:
        for _ in range(9000):
            o = rng.randint(1,m-1)
            p = rng.randint(1,m-o)
            density = rng.choice([.35,.55,.72,.90,1.0])
            yield construct(o,p,[
                rng.randint(1,2) if rng.random() < density else 0 for _ in pairs])

def geometry(F):
    R = [f | union(F,f) for f in F]
    M = [[2*((f>>j)&1)-((rr>>j)&1) for j in range(len(F))]
         for f,rr in zip(F,R)]
    return R, M

def strong(F):
    for adj in (F,[sum(1<<j for j,f in enumerate(F) if f>>i&1)
                   for i in range(len(F))]):
        S = 1
        while (T := S | union(adj,S)) != S:
            S = T
        if S != (1<<len(F))-1: return False
    return True

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def exact_repair(F,w,s):
    live = [i for i in range(len(F)) if i not in (0,s)]
    pack = lambda S: sum(1<<j for j,i in enumerate(live) if S>>i&1)
    H = [pack(F[i]) for i in live]
    R,M = geometry(H)
    v = [w[i] for i in live]
    mass = lambda S: sum(v[i] for i in bits(S))
    b = [dot(row,v) for row in M]
    seed = sum(1<<i for i,x in enumerate(b) if x<=0)
    tests = Counter()
    best = None
    for O in range(1<<len(v)):
        profit = 2*mass(O)-mass(O|union(H,O))
        if profit<=0: continue
        tests['profitable']+=1
        I = seed
        while not I&O:
            L = max([0]+[mass(O&~R[k])-b[k] for k in bits(I)])
            J = I | sum(1<<i for i,x in enumerate(b) if x<=L and H[i]&I)
            if J == I: break
            I = J
        if I&O:
            tests['blocked_at_seed' if seed&O else 'blocked_after_propagation']+=1
        else:
            tests['feasible']+=1
            if best is None: best=(O,I,L)
    return live,b,dict(tests),best

found = {}
screens = Counter()
for n in range(4,11):
    for F in graphs(n,n<=5):
        d = 0
        R,M = geometry(F)
        clean = sum(1<<s for s in bits(F[0]) if not R[s]&1)
        if not clean: continue
        incoming = sum(1<<i for i,f in enumerate(F) if f&1)
        holes = R[0]&~(incoming|F[0])
        if not strong(F): continue
        e = [((clean>>i)&1)-((holes>>i)&1) for i in range(n)]
        for mode in ('unit_light','unit','strict_light','strict'):
            if mode in found: continue
            unit = mode.startswith('unit')
            light = mode.endswith('light')
            # Impose g_i=1 (or >=1), g_d<=0 and the stated tail surplus.
            eq = M[1:] if unit else []
            le = [[-x for x in e],M[0]]
            rhs = [-1,0]
            if not unit:
                le.extend([[-x for x in row] for row in M[1:]])
                rhs.extend([-1]*(n-1))
            if light:
                for i in range(1,n):
                    c = [0]*n
                    c[0],c[i] = 1,-1
                    le.append(c); rhs.append(0)
            screens[mode]+=1
            sol = linprog(np.ones(n),A_ub=le,b_ub=rhs,A_eq=eq or None,
                          b_eq=([1]*(n-1)) if eq else None,
                          bounds=(1/128,None),method="highs")
            if not sol.success: continue
            w = [Fraction(float(t)).limit_denominator(100000) for t in sol.x]
            if not (all(x>0 for x in w) and all(dot(a,w)<=y for a,y in zip(le,rhs))
                    and all(dot(a,w)==1 for a in eq)): continue
            cert = [(s,exact_repair(F,w,s)) for s in bits(clean)]
            if any(data[-1] is not None for s,data in cert):
                print("STRICT REPAIR",mode,n,F,w,cert)
                raise SystemExit
            found[mode] = (n,F,w,cert)
            print("WITNESS",mode,"n",n,"first", [list(bits(f)) for f in F],
                  "w",list(map(str,w)),"gaps",list(map(str,[dot(a,w) for a in M])),
                  "clean",list(bits(clean)),"holes",list(bits(holes)),
                  "excess",str(dot(e,w)))
            print("exact exhaustive repairs (s,live,b,profitable obstruction counts,best)",cert)
        if len(found)==4: break
    if len(found)==4: break
print("certified modes",list(found),"LP screens (not exclusion certificates)",dict(screens))
```
