```python
from itertools import combinations
from functools import lru_cache
from fractions import Fraction
from math import gcd, lcm, comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog

start = monotonic()
n = 7
base = np.array([[5,3,3,1,0,0,0], [5,3,2,1,0,0,0], [9,4,4,3,3,0,0]])

def tableaux(boundary, limit=4, save=False):
    L, U, V = [v.tolist() for v in boundary]
    cells = [(i,c) for i in range(n) for c in range(V[i], L[i], -1)]
    pos = {p:k for k,p in enumerate(cells)}
    m = len(cells)
    last = max(j for j in range(n) if U[j])
    top = [pos.get((i-1,c), m) for i,c in cells]
    right = [pos.get((i,c+1), m+1) for i,c in cells]
    hi = [min(i, last-sum(V[r] >= c for r in range(i+1,n))) for i,c in cells]
    word = [0]*m + [-1,last]
    used = [0]*n
    out = []
    count = 0
    def visit(k):
        nonlocal count
        if k == m:
            count += 1
            if save:
                a = np.zeros((n,n), dtype=int)
                for (i,c),j in zip(cells,word):
                    a[i,j] += 1
                out.append(a)
            return
        for j in range(word[top[k]]+1, min(word[right[k]],hi[k])+1):
            if used[j] == U[j] or (j and used[j] == used[j-1]):
                continue
            used[j] += 1
            word[k] = j
            visit(k+1)
            used[j] -= 1
            if count >= limit:
                return
    visit(0)
    return out if save else count

# LR slacks: nonnegativity, column strictness, and lattice reading word.
def slacks(X,L):
    H = X.cumsum(axis=1)
    V = X.cumsum(axis=0)
    s = []
    for i in range(n):
        for j in range(i+1):
            s.append(X[i,j])
            if i:
                s.append(L[i-1]-L[i] + (H[i-1,j-1] if j else 0) - H[i,j])
            if j:
                s.append(V[i-1,j-1]-V[i-1,j]-X[i,j])
    return np.array(s)

free = [(i,j) for i in range(1,n-1) for j in range(i)]
f = len(free)
D = np.zeros((n,n,f), dtype=int)
for k,(i,j) in enumerate(free):
    D[i,j,k] = D[-1,i,k] = 1
    D[i,i,k] = D[-1,j,k] = -1
N = slacks(D, np.zeros(n,dtype=int))
seed = np.array(tableaux(base,save=True))
assert len(seed) == 3
Q = np.array([slacks(x,base[0]) for x in seed])
assert Q.min() >= 0
Z = np.array([[x[i,j] for i,j in free] for x in seed])
v,w = Z[1]-Z[0],Z[2]-Z[0]
minors = [(int(v[i]*w[j]-v[j]*w[i]),i,j) for i,j in combinations(range(f),2)]
assert gcd(*(d for d,i,j in minors)) == 1
print("seed tableaux (rows of letters):",
      [["".join(str(j+1)*int(a) for j,a in enumerate(row)) for row in x] for x in seed],
      "lattice minor gcd = 1", flush=True)

def bits(flags):
    return sum(1 << i for i,t in enumerate(flags) if t)

common = bits((Q == 0).all(axis=0) & (N != 0).any(axis=1))
edges = [bits((Q[k]>0) & (Q[(k+1)%3]==0) & (Q[(k+2)%3]==0)) for k in range(3)]
full = (1 << len(N))-1
names, boundaries, generators, masks = [], [], [], []
for p in range(1,8):
    for q in range(1,8):
        for j in range(max(0,p+q-7),min(p,q)+1):
            t = np.arange(n)
            g = np.array([(t<p)*1,(t<q)*1,(t<j)*1+(t<p+q-j)*1])
            x = np.zeros((n,n),dtype=int)
            for k in range(q):
                x[k if k<j else p+k-j,k] = 1
            s = slacks(x,g[0])
            assert s.min() >= 0 and np.array_equal(x.sum(axis=0),g[1])
            assert np.array_equal(x.sum(axis=1),g[2]-g[0])
            names.append((p,q,j))
            boundaries.append(g)
            generators.append(x)
            masks.append(bits(s==0))
print("generators:",len(names),flush=True)

def rank_mod(A):
    basis = {}
    for row in A:
        t = [int(x)%101 for x in row]
        for j in range(f):
            if not t[j]:
                continue
            if j not in basis:
                b = pow(t[j],-1,101)
                basis[j] = [(x*b)%101 for x in t]
                break
            b = t[j]
            t = [(x-b*y)%101 for x,y in zip(t,basis[j])]
    return len(basis)

@lru_cache(None)
def plane_cert(mask):
    A = np.array([row for i,row in enumerate(N) if mask & (1<<i)],dtype=int).reshape(-1,f)
    assert not (A@v).any() and not (A@w).any()
    if rank_mod(A) < f-2:
        from sympy import Matrix
        if Matrix(A).rank() < f-2:
            return False
    # Positive relation on all tight normals forces every one to stay tight.
    res = linprog(np.ones(len(A)), A_eq=A.T, b_eq=-A.sum(axis=0), method="highs-ds")
    if not res.success:
        return False
    co = [1+Fraction(float(z)).limit_denominator(100000) for z in res.x]
    den = lcm(*(x.denominator for x in co))
    u = np.array([int(x*den) for x in co],dtype=object)
    assert min(u)>0 and not (u@A.astype(object)).any()
    return True

def witness(S):
    x = seed[0] + sum(generators[h] for h in S)
    b = base + sum(boundaries[h] for h in S)
    s = slacks(x,b[0])
    det,i,j = next((d,i,j) for d,i,j in minors if d)
    a = np.zeros(f,dtype=int)
    c = a.copy()
    a[i],a[j] = w[j],-w[i]
    c[i],c[j] = -v[j],v[i]
    if det<0:
        det,a,c = -det,-a,-c
    eq = det*np.eye(f,dtype=int)-np.outer(v,a)-np.outer(w,c)
    tests = [(z,0) for h in eq if h.any() for z in (h,-h)]
    tests += [(-a,0),(-c,0),(a+c,det)]
    for h,ub in tests:
        r = linprog(-h,A_ub=-N,b_ub=s,bounds=(None,None),method="highs-ds")
        assert r.success
        if -r.fun <= ub+1e-7:
            continue
        z = [Fraction(float(t)).limit_denominator(1000000) for t in r.x]
        den = lcm(*(t.denominator for t in z))
        dz = np.array([int(t*den) for t in z],dtype=object)
        assert min(s*den+N@dz)>=0 and h@dz>den*ub
        point = den*x + D@dz
        print("ESCAPE", [names[t] for t in S], "boundary",b.tolist(),
              "base arrays",(seed+x-seed[0]).tolist(),"scale",den,
              "extra integral array",point.tolist(),"H(D) >=",comb(den+2,2)+1,flush=True)
        return
    raise AssertionError("Containment fast path failed but no separating objective found an escape")

def experiment():
    previous = {()}
    for size in (1,2,3):
        good = set()
        tested = four = 0
        for S in combinations(range(len(names)),size):
            if size>1 and any(T not in previous for T in combinations(S,size-1)):
                continue
            if monotonic()-start > 255:
                print("TIME GUARD: partial size",size,"tested",tested,"base-three",len(good),
                      "direct fourths",four,"last support",S,flush=True)
                return
            b = base + sum(boundaries[h] for h in S)
            k = tableaux(b)
            tested += 1
            assert k>=3
            if k==4:
                four += 1
                continue
            m = full
            for h in S:
                m &= masks[h]
            # An active LR inequality on the relative interior of each edge
            # bounds that edge's half-plane once the affine hull is certified.
            if not (plane_cert(common&m) and all(e&m for e in edges)):
                witness(S)
                return
            good.add(S)
        total = comb(len(names),size)
        print("support size",size,"total",total,"direct counts",tested,
              "inherited >=4",total-tested,"direct >=4",four,
              "certified triangles",len(good),"distinct plane LP cache",plane_cert.cache_info(),
              "seconds",round(monotonic()-start,2),flush=True)
        if good:
            S = max(good,key=lambda t:(len(set().union(*(set(names[i]) for i in t))),sum(t)))
            b = base+sum(boundaries[h] for h in S)
            print("example",[names[h] for h in S],b.tolist(),
                  "exact H(1),H(2),H(3)",[tableaux(t*b,limit=11) for t in (1,2,3)],flush=True)
        previous = good

experiment()
```
