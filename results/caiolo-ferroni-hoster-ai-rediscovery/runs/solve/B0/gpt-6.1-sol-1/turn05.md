```python
# Self-contained: the sandbox does not preserve files or Python variables.
import math, time, random
from functools import lru_cache
import numpy as np
import sympy as sp

x = sp.Symbol("x")
start = time.time()

def add(a, b, c=1):
    a = list(a) + [0]*max(0, len(b)-len(a))
    for j,v in enumerate(b): a[j] += c*v
    return a

def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        if u:
            for j,v in enumerate(b): c[i+j] += u*v
    return c

@lru_cache(None)
def E(n):
    a = [1]
    for k in range(2,n+1):
        b = [0]*k
        for j,c in enumerate(a):
            b[j] += (j+1)*c
            b[j+1] += (k-j-1)*c
        a = b
    return tuple(a)

@lru_cache(None)
def B(n):
    p = [1]+[0]*n
    for k in range(1,n+1): p = add(p,[0]+list(E(k)),math.comb(n,k))
    return tuple(p)

@lru_cache(None)
def UF(r,n):
    if not r: return (1,), (1,)
    h = [math.comb(n-1,r-1)]+[0]*(r-1)
    f = h+[0]
    for j in range(r):
        c = math.comb(n,j)*math.comb(n-j-1,r-j-1)
        if r-j>1: h = add(h,[0]+mul(E(j),[1]*(r-j-1)),c)
        f = add(f,[0]+mul(E(j),[1]*(r-j)),c)
    assert h == h[::-1] and f == f[::-1]
    return tuple(h),tuple(f)

def gamma(h):
    h = list(h)
    assert h == h[::-1], h
    d = len(h)-1
    rem = h[:]
    g = []
    for i in range(d//2+1):
        c = rem[i]
        g.append(c)
        for j in range(d-2*i+1): rem[i+j] -= c*math.comb(d-2*i,j)
    assert not any(rem)
    return g

tested = {}
candidate = None
def check(h, description):
    global candidate
    g = gamma(h)
    assert min(g) >= 0, (description,h,g)
    if len(g)<3: return False
    if len(g)==3:
        suspect = g[1]**2 < 4*g[0]*g[2]
    else:
        d = len(g)-1
        if not g[0] or not g[-1]: return False
        s = (math.log(g[0])-math.log(g[-1]))/d
        logs = [math.log(c)+i*s if c else -math.inf for i,c in enumerate(g)]
        m = max(logs)
        roots = np.polynomial.polynomial.polyroots([math.exp(v-m) for v in logs])
        suspect = any(abs(z.imag)>1e-4*max(1,abs(z.real)) for z in roots)
    if suspect:
        p = sp.Poly.from_list(g[::-1],x).sqf_part()
        nr = p.count_roots(-sp.oo,0)
        if nr < p.degree():
            candidate = description,list(h),g,(p.degree(),nr)
            print("EXACT FAILURE:",candidate,flush=True)
            return True
    return False

# Gaussian-binomial flat counts in projective geometries.
for q in [2,3,4,5,7,11,101]:
    Fs = [[1]]
    for r in range(1,23):
        G = [1]
        for j in range(1,r+1):
            G.append(G[-1]*(q**(r-j+1)-1)//(q**j-1))
        f,h = [0]*(r+1),[0]*r
        for j in range(r):
            c = G[j]*(-1)**(r-j+1)
            f = add(f,mul(Fs[j],[1]*(r-j+1)),c)
            h = add(h,mul(Fs[j],[1]*(r-j)),c)
        Fs.append(f)
        tested["projective"] = tested.get("projective",0)+1
        if check(h,("PG",r,q)): break
    if candidate: break
print("Projective geometries finished:",tested,"seconds",round(time.time()-start,2),flush=True)

# Partition lattices, computed from upper-interval self-similarity.
S,A = [[1]],[[1,1]]
for n in range(1,34):
    if candidate: break
    row = [0]*(n+1)
    for k in range(1,n+1):
        row[k] = (S[-1][k-1] if k-1<len(S[-1]) else 0)+(k*S[-1][k] if k<len(S[-1]) else 0)
    S.append(row)
    if n==1: continue
    a = [-(-1)**n]*(n+1)
    for k in range(1,n):
        a = add(a,mul(A[k-1],[1]*(n-k+1)),-row[k]*(-1)**(n-k))
    A.append(a)
    assert a[0]==a[-1]==0
    h = a[1:-1]
    if n==4: print("Partition lattice on 4 elements:",h,flush=True)
    tested["partition"] = tested.get("partition",0)+1
    if check(h,("partition lattice",n)): break
print("Partition lattices finished:",tested,"seconds",round(time.time()-start,2),flush=True)

# Sparse-paving parameter scan. A flagged value still needs a block construction.
for r in range(5,25):
    if candidate: break
    for n in range(r+2,min(55,2*r+15)):
        h,_ = UF(r,n)
        delta = add(UF(r-1,r)[1],B(r-1),-r)
        bound = math.comb(n,r-1)//r
        for nu in sorted(set([0,1,bound//4,bound//2,3*bound//4,bound])):
            tested["sparse_paving_parameters"] = tested.get("sparse_paving_parameters",0)+1
            if check(add(h,delta,nu),("sparse paving parameters; feasibility UNVERIFIED",r,n,nu)):
                break
        if candidate: break
print("Sparse-paving parameter scan finished:",tested,"seconds",round(time.time()-start,2),flush=True)

# Actual paving matroids. Nontrivial hyperplanes have pairwise intersection <= r-2.
random.seed(903117)
while candidate is None and time.time()-start < 235:
    r = random.randint(5,26)
    n = random.randint(r+1,min(65,3*r+10))
    h = list(UF(r,n)[0])
    blocks = []
    if random.random()<.4:
        blocks.append(frozenset(random.sample(range(n),random.randint(r,n-1))))
    for _ in range(random.randint(5,80)):
        size = random.randint(r,min(n-1,r+7))
        block = frozenset(random.sample(range(n),size))
        if all(len(block & other)<=r-2 for other in blocks): blocks.append(block)
    for block in blocks:
        h = add(h,UF(r-1,len(block))[1])
        h = add(h,B(r-1),-math.comb(len(block),r-1))
    tested["actual_paving"] = tested.get("actual_paving",0)+1
    if check(h,("paving",r,n,[sorted(b) for b in blocks])): break

print("COUNTS:",tested)
print("ELAPSED:",round(time.time()-start,2))
print("CANDIDATE:",candidate)
```

