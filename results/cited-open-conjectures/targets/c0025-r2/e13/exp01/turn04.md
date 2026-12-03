```python
import itertools, math, time
from collections import deque, Counter
from fractions import Fraction
from functools import lru_cache
import numpy as np
import sympy as sp

start = time.monotonic()
def orbit(gs, a):
    seen = {a}
    q = deque([a])
    while q:
        i = q.popleft()
        for g in gs:
            j = int(g[i])
            if j not in seen:
                seen.add(j)
                q.append(j)
    return sorted(seen)

def set_action(gs, S, limit):
    rows = [np.array(sorted(S), dtype=np.int16)]
    keys = {rows[0].tobytes(): 0}
    out = []
    for row in rows:
        a = []
        for g in gs:
            u = np.sort(g[row])
            k = u.tobytes()
            if k not in keys:
                keys[k] = len(rows)
                rows.append(u)
                assert len(rows) <= limit
            a.append(keys[k])
        out.append(a)
    assert len(rows) == limit
    return np.array(rows), np.array(out, np.int16).T.copy()

I = np.eye(7, dtype=int)
B = 2*I.copy()
for i,j in [(0,1),(0,2),(2,3),(0,4),(4,5),(5,6)]:
    B[i,j] = B[j,i] = -1
V = np.array([v for v in itertools.product(range(3),repeat=7)
              if next((a for a in v if a),0)==1])
norms = np.sum((V@B)*V,axis=1)%3
other = V[np.where(norms==1)[0][0]]
V = V[norms==2]
idx = {tuple(v):i for i,v in enumerate(V)}
def matrix(r):
    return (I - (2*pow(int(r@B@r)%3,-1,3))*np.outer(r,r@B))%3
def lines(A):
    U = V@A.T%3
    U = U*U[np.arange(len(U)),(U!=0).argmax(axis=1),None]%3
    return np.array([idx[tuple(v)] for v in U],np.int16)
w = [lines(matrix(r)) for r in I]
roots = orbit(w,idx[tuple(I[0])])
rr = list(I)+[V[next(i for i in range(351) if i not in roots)]]
M = np.array([-matrix(r)%3 for r in rr])
h = np.array([lines(m) for m in M])
sets, act = set_action(h,roots,3159)
P = np.concatenate((h,351+act),axis=1)
ix = {s.tobytes():i+351 for i,s in enumerate(sets)}
x = np.full(3510,-1,np.int16)
x[351] = 351
for i in range(351):
    if i in roots:
        x[i] = i
    else:
        j = ix[np.sort(lines(matrix(V[i]))[roots]).tobytes()]
        x[i],x[j] = j,i
free = set(np.flatnonzero(x<0))
opts, obs = [], []
while free:
    o = orbit(P[:7],min(free))
    free.difference_update(o)
    obs.append(o)
    where = {v:i for i,v in enumerate(o)}
    A = np.empty((len(o),len(o)),np.int16)
    A[0] = o
    q = deque([0])
    seen = {0}
    ok = np.ones(len(o),bool)
    while q:
        i = q.popleft()
        for k,g in enumerate(P[:7]):
            j = where[g[o[i]]]
            a = g[A[i]]
            if j not in seen:
                A[j] = a
                seen.add(j)
                q.append(j)
            else:
                ok &= A[j]==a
    opts.append([A[:,i].copy() for i in np.flatnonzero(ok)])
ids = np.arange(3510)
solutions = []
for choice in itertools.product(*opts):
    for o,m in zip(obs,choice):
        x[o] = m
    if (np.array_equal(x[x],ids) and np.count_nonzero(x==ids)==694 and
        np.array_equal(x[P[7][x]],P[7][x[P[7]]])):
        solutions.append(x.copy())
assert len(solutions)==1
P = np.vstack((P,solutions[0]))
_,Q = set_action(P,range(351),14080)
print("constructed both actions", round(time.monotonic()-start,1), flush=True)

# The full orthogonal group can fuse two Omega classes. Evaluate both
# orientations by conjugating the generators by one norm-1 reflection.
pairs = [None]*351
a0 = idx[tuple(I[0])]
pairs[a0] = Q[0]
q = deque([a0])
while q:
    i = q.popleft()
    for k,g in enumerate(h):
        j = int(g[i])
        if pairs[j] is None:
            pairs[j] = Q[k][pairs[i][Q[k]]]
            q.append(j)
assert all(a is not None for a in pairs)
s = lines(matrix(other))
Q1 = [pairs[s[idx[tuple(r)]]] for r in rr]
ID = np.arange(14080,dtype=np.int16)

def rref(a):
    a = a.copy()%3
    k = 0
    piv = []
    for j in range(a.shape[1]):
        nz = np.flatnonzero(a[k:,j])
        if not len(nz): continue
        i = k+int(nz[0])
        a[[k,i]] = a[[i,k]]
        a[k] = a[k]*a[k,j]%3
        v = a[:,j].copy()
        v[k] = 0
        a = (a-v[:,None]*a[k])%3
        piv.append(j)
        k += 1
        if k==len(a): break
    return a,piv

def kernel(a):
    a,piv = rref(a)
    free = [j for j in range(a.shape[1]) if j not in piv]
    out = np.zeros((a.shape[1],len(free)),int)
    out[free] = np.eye(len(free),dtype=int)
    out[piv] = -a[:len(piv),free]
    return out%3

def prod(it): return math.prod(it)
def spord(n,q):
    assert n%2==0
    return q**((n//2)**2)*prod(q**(2*i)-1 for i in range(1,n//2+1))
def oord(n,disc):
    if n%2: return 2*spord(n-1,3)
    b = n//2
    sign = 1 if (-1)**b*disc%3==1 else -1
    return 2*3**(b*(b-1))*(3**b-sign)*prod(3**(2*i)-1 for i in range(1,b))
O = oord(7,2)
H = O//4
G = 14080*H
T = sp.Symbol("T")
@lru_cache(None)
def factors(cp):
    return [(tuple(int(v)%3 for v in f.all_coeffs()),e)
            for f,e in sp.Poly.from_list(cp,T,modulus=3).factor_list()[1]]
Binv = np.array(sp.Matrix(B).inv_mod(3)).astype(int)
lie = []
for i in range(7):
    for j in range(i):
        u = np.zeros((7,7),int)
        u[i,j],u[j,i] = 1,-1
        lie.append(Binv@u%3)
lie = np.array(lie)
def orth_class(A):
    # Wall's primary partitions and signed multiplicity forms, for O, not Omega.
    cp = tuple(int(v)%3 for v in sp.Matrix(A).charpoly().all_coeffs())
    cent = 1
    dim = 21-len(rref((A@lie-lie@A).reshape(21,49).T)[1])
    sig = []
    for p,e in factors(cp):
        deg = len(p)-1
        dual = tuple(v*p[-1]%3 for v in reversed(p))
        if p>dual: continue
        N = np.zeros((7,7),int)
        for v in p: N = (N@A+v*I)%3
        E = [I]
        K = [np.zeros((7,0),int)]
        while K[-1].shape[1]<deg*e:
            E.append(E[-1]@N%3)
            K.append(kernel(E[-1]))
        nums = [u.shape[1]//deg for u in K]
        nums.append(nums[-1])
        for d in range(1,len(K)):
            m = 2*nums[d]-nums[d-1]-nums[d+1]
            if not m: continue
            disc = 0
            if p!=dual:
                q = 3**deg
                cent *= prod(q**m-q**i for i in range(m))
                dim -= deg*m*m
            elif deg>1:
                b = deg//2
                q = 3**b
                cent *= q**(m*(m-1)//2)*prod(q**i-(-1)**i for i in range(1,m+1))
                dim -= b*m*m
            elif d%2==0:
                cent *= spord(m,3)
                dim -= m*(m+1)//2
            else:
                F = K[d].T@B@E[d-1]@K[d]%3
                assert np.array_equal(F,F.T)
                jj = rref(F)[1]
                assert len(jj)==m
                disc = int(sp.Matrix(F[np.ix_(jj,jj)]).det())%3
                cent *= oord(m,disc)
                dim -= m*(m-1)//2
            sig.append((p,d,m,disc))
    assert dim>=0
    cent *= 3**dim
    assert O%cent==0
    return tuple(sorted(sig)),O//cent

def ppow(p,e):
    y = np.arange(len(p),dtype=np.int16)
    while e:
        if e%2: y = p[y]
        p = p[p]
        e //= 2
    return y
def mpow(a,e):
    y = I
    while e:
        if e%2: y = y@a%3
        a = a@a%3
        e //= 2
    return y
def cyc(p):
    seen = bytearray(len(p))
    cnt = Counter()
    for i in range(len(p)):
        if seen[i]: continue
        j,n = i,0
        while not seen[j]:
            seen[j]=1
            j,n = int(p[j]),n+1
        cnt[n]+=1
    return cnt

rng = np.random.default_rng(832)
classes = {}
coarse = Counter()
mass = 0
fixed = Counter()
samples = 0
while mass<H and time.monotonic()-start<275:
    if samples==0: word = []
    elif samples<9: word = [samples-1]
    else: word = rng.integers(0,8,size=int(rng.integers(45,96))).tolist()
    samples += 1
    mat,perm = I,np.arange(351,dtype=np.int16)
    for k in word: mat,perm = M[k]@mat%3,h[k][perm]
    c = cyc(perm)
    order = math.lcm(*c)
    for e in range(1,order+1):
        if order%e: continue
        b = Counter()
        for l,v in c.items():
            a = math.gcd(l,e)
            b[l//a] += a*v
        bucket = tuple(sorted(b.items()))
        coarse[bucket] += 1
        v = coarse[bucket]
        if v>3 and v & (v-1): continue
        key,size = orth_class(mpow(mat,e))
        if key in classes: continue
        pi = []
        for gens in [Q,Q1]:
            u = ID
            for k in word: u = gens[k][u]
            pi.append(int(np.count_nonzero(ppow(u,e)==ID)))
        assert min(pi)>0
        mass += size
        classes[key] = (size,pi)
        for z in pi: fixed[z] += Fraction(size,2)
        assert mass<=H
        if len(classes)%10==0:
            print("O-classes in H:",len(classes),"unaccounted H elements:",H-mass,
                  "samples:",samples,flush=True)
print("O-class mass",mass,"of",H,"classes",len(classes),"samples",samples,flush=True)
print("H counts by coset fixed points:",sorted((k,str(v)) for k,v in fixed.items()),flush=True)
if mass==H:
    nonzeros = {k:14080*v/k for k,v in fixed.items()}
    assert all(v.denominator==1 for v in nonzeros.values())
    assert sum(k*v for k,v in nonzeros.items())==G and fixed[14080]==1
    D = G-sum(nonzeros.values())
    print("G",G,"H",H,"degree",14080,"Burnside",sum(k*v for k,v in nonzeros.items()),
          "D",D,"delta",D/G,"325D-89G",325*D-89*G,flush=True)
else:
    # Each as yet unclassified H element contributes at most 1 to sum 1/fix.
    known = sum(v/k for k,v in fixed.items())
    print("rigorous delta interval",1-(known+H-mass)/H,1-known/H,flush=True)
```

