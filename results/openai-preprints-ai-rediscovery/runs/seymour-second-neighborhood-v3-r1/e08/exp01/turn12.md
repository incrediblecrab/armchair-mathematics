```python
from itertools import product, combinations, islice
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog

# At order seven, allow ANY number of omitted old seconds outside the
# gain cells, but require compatibility with minimal order for every batch.
# On a proper induced directed cycle, weakening even one second makes
# the cycle strict: the inequalities w[i+1] > alpha[i]*w[i+2] are
# feasible whenever all 0 <= alpha[i] <= 1 and prod(alpha) < 1.
n = 7
u = np.arange(3)
v = u+3
s = (u+1)%3
p = (u-1)%3
spec = np.array(list(product(range(2),range(3),range(3),range(3))))
subs = [np.array(S) for k in range(3,n) for S in combinations(range(n),k)]
binary = np.array([z for z in product(range(2),repeat=n) if any(z)])
stats = Counter()

def signed(F):
    return F-((F@F>0)&(F==0)&~np.eye(F.shape[-1],dtype=bool)).astype(int)

def cycle_filter(J,allowed):
    for S in subs:
        X = J[:,S[:,None],S]
        ok = np.all(X.sum(1)==1,axis=1)&np.all(X.sum(2)==1,axis=1)
        ii = np.flatnonzero(ok)
        if not len(ii): continue
        # A union of two directed cycles is harmless here: each component
        # separately yields the same prohibition on its own second cells.
        g,a,b = np.where((X[ii]@X[ii])>0)
        allowed[ii[g],S[a],S[b]] = False

def certificate(M):
    k = len(M)
    z = linprog(np.zeros(k),A_ub=M.T,b_ub=np.zeros(k),
                A_eq=np.ones((1,k)),b_eq=[1],bounds=(0,None),method="highs")
    dual = z.success
    if not dual:
        assert z.status==2
        z = linprog(np.ones(k),A_ub=-M,b_ub=-np.ones(k),bounds=(1,None),method="highs")
        assert z.success
    f = [Fraction(float(t)).limit_denominator(100000) for t in z.x]
    d = lcm(*(x.denominator for x in f))
    x = np.array([int(t*d) for t in f],dtype=object)
    if dual: assert min(x)>=0 and max(x)>0 and max(x@M)<=0
    else: assert min(x)>0 and min(M@x)>0
    return dual,x

def test(block):
    codes = np.array(block)
    F = np.zeros((len(block),n,n),dtype=int)
    F[:,u,u[s]] = F[:,v,v[s]] = 1
    for i in u:
        t = spec[codes[:,i]]
        F[:,v[s[i]],u[i]] = t[:,0]
        F[:,u[i],v[p[i]]] = t[:,1]==1
        F[:,v[p[i]],u[i]] = t[:,1]==2
        F[:,u[i],6],F[:,6,u[i]] = t[:,2]==1,t[:,2]==2
        F[:,v[i],6],F[:,6,v[i]] = t[:,3]==1,t[:,3]==2
    R = F+F@F>0
    good = np.ones(len(F),dtype=bool)
    for i in u:
        K = (F[:,v[i]]>0)&~R[:,u[i]]
        L = (F[:,:,u[i]]>0)&~R[:,:,v[i]]
        good &= K[:,v[s[i]]]&L[:,u[p[i]]]&(K.sum(1)==1)&(L.sum(1)==1)
    F,codes = F[good],codes[good]
    stats["valid rotation orbits"] += len(F)
    if not len(F): return
    M = signed(F)
    allowed = M==-1
    allowed[:,u,v] = False
    for mask in range(8):
        J = F.copy()
        J[:,u,v] += np.array([mask>>int(i)&1 for i in u])
        cycle_filter(J,allowed)
    stats["with at least one unexposed old second"] += int(np.any(allowed,axis=(1,2)).sum())
    Amax = M+allowed
    # If even the largest allowed matrix has a dual on either side,
    # no subset of these omissions can yield a nonnegative inverse.
    survivors = np.ones(len(M),dtype=bool)
    for A in [Amax,Amax.transpose(0,2,1)]:
        survivors &= ~np.any(np.max(binary@A,axis=2)<=0,axis=1)
    stats["pass binary-dual filter on both sides"] += int(survivors.sum())
    for z in np.flatnonzero(survivors):
        if any(certificate(A)[0] for A in (Amax[z],Amax[z].T)): continue
        stats["maximal allowed omission is strict on both sides"] += 1
        cells = list(zip(*np.where(allowed[z])))
        for size in range(1,len(cells)+1):
            for omit in combinations(cells,size):
                A = M[z].copy()
                for a,b in omit: A[a,b] = 0
                if any(np.any(np.max(binary@T,axis=1)<=0) for T in (A,A.T)): continue
                if any(certificate(T)[0] for T in (A,A.T)): continue
                stats["strict on both sides before insertions"] += 1
                certs = []
                for mask in (7,1,2,4,3,5,6):
                    J = F[z].copy()
                    J[u,v] += np.array([mask>>int(i)&1 for i in u])
                    N = signed(J)+A-M[z]
                    d,y = certificate(N)
                    if not d: break
                    d,x = certificate(N.T)
                    if not d: break
                    certs.append((mask,y.tolist(),x.tolist()))
                if len(certs)==7:
                    stats["all seven batches have two-sided duals"] += 1
                    if stats["all seven batches have two-sided duals"]==1:
                        print("first relaxed candidate, not a graph",codes[z].tolist(),omit,certs)
orbits = (t for t in product(range(len(spec)),repeat=3)
          if t<=t[1:]+t[:1] and t<=t[2:]+t[:2])
while batch := list(islice(orbits,512)):
    test(batch)
print(dict(stats))
```
