```python
from itertools import permutations
from functools import reduce
from fractions import Fraction as F
from math import gcd, lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Determine whether the sharp half-unit gain on the four requested cores
# persists on both maximal planar six-vertex cores.
def rays(m, odd, base):
    D = m+2
    R = [(tuple(int(i==j) for i in range(D)), ((1<<D)-1) ^ (1<<j)) for j in range(D)]
    for j,I in enumerate(odd,D):
        c = sum(base[i] for i in I)-7
        val = [sum(v[i] for i in I)-2*v[m]+c*v[-1] for v,_ in R]
        neg = [i for i,t in enumerate(val) if t<0]
        if not neg:
            continue
        pos = [i for i,t in enumerate(val) if t>0]
        nxt = [(v,a|((1<<j) if val[i]==0 else 0)) for i,(v,a) in enumerate(R) if val[i]>=0]
        on = [0]*j
        for i,(_,a) in enumerate(R):
            ib = 1<<i
            while a:
                b = a & -a
                on[b.bit_length()-1] |= ib
                a ^= b
        full = (1<<len(R))-1
        for i in pos:
            u,au = R[i]
            for t in neg:
                v,av = R[t]
                a = common = au&av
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
                    nxt.append((tuple(x//g for x in w),common|(1<<j)))
        R = nxt
    return [v for v,a in R]

def cycle_list(E):
    lookup = {e:i for i,e in enumerate(E)}
    C = []
    for r in range(3,7):
        for q in permutations(range(6),r):
            if q[0]!=min(q) or q[1]>=q[-1]:
                continue
            edges = [tuple(sorted((q[i-1],q[i]))) for i in range(r)]
            if all(e in lookup for e in edges):
                I = tuple(sorted(lookup[e] for e in edges))
                C.append((sum(1<<i for i in I),I))
    return sorted(C,key=lambda c:(len(c[1]),c[1]))

def representatives(E):
    aut = []
    for q in permutations(range(6)):
        f = [tuple(sorted((q[u],q[v]))) for u,v in E]
        if all(e in E for e in f):
            aut.append(tuple(E.index(e) for e in f))
    seen = set()
    for p in range(1<<len(E)):
        if p not in seen:
            orbit = {sum(((p>>i)&1)<<a[i] for i in range(len(E))) for a in aut}
            assert not seen.intersection(orbit)
            seen.update(orbit)
            yield p,len(orbit)
    assert len(seen)==1<<len(E)

def integers(vec):
    f = [F(float(x)).limit_denominator(10**6) for x in vec]
    den = lcm(*(x.denominator for x in f))
    return np.array([int(x*den) for x in f],dtype=object),den

V = (np.arange(64)[None,:] >> np.arange(6)[:,None]) & 1
A = np.column_stack((np.vstack((np.ones(64,dtype=int),V)), [-2]+[-1]*6))
obj = np.array([0]*64+[-1])
octa = [(i,j) for i in range(6) for j in range(i+1,6) if i//2!=j//2]
stack = sorted([(0,1),(2,3),(3,4),(4,5)]+[(i,j) for i in (0,1) for j in range(2,6)])
start = monotonic()
for name,E in (("octahedron",octa),("K2_join_P4",stack)):
    m = len(E)
    C = cycle_list(E)
    X = np.array([V[u]^V[v] for u,v in E])
    best = None
    witness = None
    shortcut = solved = patterns = orbits = 0
    complete = True
    for p,mult in representatives(E):
        if monotonic()-start>276:
            print("STOP before mask",p,flush=True)
            complete = False
            break
        patterns += mult
        orbits += 1
        parity = [(p>>i)&1 for i in range(m)]
        base = [2-b for b in parity]
        odd = [I for mask,I in C if (mask&p).bit_count()%2]
        if not odd:
            continue
        B = X ^ np.array(parity)[:,None]
        D = np.column_stack((B,np.zeros(m,dtype=int)))
        R = rays(m,odd,base)
        for v in R:
            *d,h,z = v
            if z==0:
                assert np.any(np.all(2*h*B<=np.array(d)[:,None],axis=0))
        for v in R:
            *d,h,z = v
            if z==0:
                continue
            K = h+2*z
            L = [x+z*b for x,b in zip(d,base)]
            U = [x-z*b for x,b in zip(L,parity)]
            if all(sum(U[i] for i in I)>=2*K+z for I in odd):
                # Empty mass z plus a recession lift of (U, K+z/2).
                assert min(U)>=0
                shortcut += 1
                continue
            rhs = [z]+[0]*6
            res = linprog(obj,A_eq=A,b_eq=rhs,A_ub=D,b_ub=L,bounds=(0,None),method="highs-ds")
            assert res.success,res.message
            w,wd = integers(res.x)
            assert all(w>=0) and list(A@w)==[x*wd for x in rhs]
            assert all(x<=y*wd for x,y in zip(D@w,L))
            gain = (F(int(w[-1]),wd)-K)/z
            valid = h%z==0 and all(x%(2*z)==0 for x in d)
            lens = tuple(F(x,z) for x in L)
            key = (not valid,F(K,z),sum(lens),lens)
            if best is None or gain<best or (gain==best and key<witness[0]):
                dual,dd = integers(list(res.eqlin.marginals)+list(res.ineqlin.marginals))
                y,s = dual[:7],dual[7:]
                assert all(s<=0) and all(A.T@y+D.T@s<=dd*obj)
                assert dd*int(obj@w)==wd*(z*y[0]+sum(a*b for a,b in zip(L,s)))
                best = gain
                witness = (key,p,lens,F(K,z),tuple(map(int,dual)),dd)
            solved += 1
    print(name,"complete",complete,"orbits",orbits,"patterns",patterns,
          "nonbipartite finite vertices: shortcut",shortcut,"optimized",solved,
          "certified shortcut gain >= 1/2; minimum optimized gain",str(best),flush=True)
    if witness:
        key,p,L,k,dual,dd = witness
        print("edge order",E,"preferred minimizer mask",p,"lengths",list(map(str,L)),
              "k",str(k),"actual integer instance",not key[0],
              "optimum ratio",str(2+1/(k+best)),"dual numerators",dual,
              "dual denominator",dd,"elapsed",round(monotonic()-start,1),flush=True)
```
