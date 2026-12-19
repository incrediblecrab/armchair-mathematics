```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
import numpy as np
import sympy as s

F = range(3)
P = [(0,)*j + (1,) + t for j in range(5) for t in product(F, repeat=4-j)]
ix = {p:i for i,p in enumerate(P)}
def norm(p):
    u = next(a for a in p if a)
    return tuple(u*a % 3 for a in p)

B = {i for i,(h,a,b,c,d) in enumerate(P) if not h and (a*a+b*b+c*c+2*d*d)%3 == 0}
fixed = {i for i,(h,a,b,c,d) in enumerate(P) if h and c == d == 0}
gens = []
for k in range(7):
    perm = []
    for h,a,b,c,d in P:
        v = [a,b,c,d]
        if k < 2: v[k] = (v[k]+h)%3
        elif k < 6: v[k-2] = -v[k-2]%3
        else: v[0],v[1] = v[1],v[0]
        perm.append(ix[norm((h,*v))])
    assert {perm[i] for i in B} == B and {perm[i] for i in fixed} == fixed
    gens.append(perm)

M = list(combinations_with_replacement(range(5),3))
V = np.array([[p[a]*p[b]*p[c]%3 for a,b,c in M] for p in P], dtype=np.int64)
def rref(A):
    A = A.copy()%3
    piv = []
    for c in range(A.shape[1]):
        k = len(piv)
        nz = np.flatnonzero(A[k:,c])
        if not len(nz): continue
        j = k+int(nz[0])
        A[[k,j]] = A[[j,k]]
        A[k] = A[k]*A[k,c]%3
        col = A[:,c].copy()
        col[k] = 0
        A = (A-col[:,None]*A[k])%3
        piv.append(c)
    return A[:len(piv)], piv

def pair_key(C,D):
    return tuple(sorted((tuple(sorted(C)),tuple(sorted(D)))))
def orbit(pair):
    seen = {pair}
    stack = [pair]
    while stack:
        C,D = stack.pop()
        for g in gens:
            q = pair_key((g[i] for i in C),(g[i] for i in D))
            if q not in seen:
                seen.add(q)
                stack.append(q)
    return seen

X = s.symbols('x0:5')
def chart(forms,k):
    # Disjoint projective strata: earlier coordinates zero, x_k=1.
    sub = {X[i]:int(i==k) for i in range(k+1)}
    polys = [f.subs(sub, simultaneous=True) for f in forms]
    Y = X[k+1:]
    if not Y:
        return ("empty",) if any(int(f)%3 for f in polys) else ("finite",1)
    G = s.groebner(polys,*Y,order="grevlex",modulus=3)
    lm = [p.LM(order=G.order).exponents for p in G.polys]
    n = len(Y)
    zero = (0,)*n
    if zero in lm: return ("empty",)
    supp = [{i for i,e in enumerate(m) if e} for m in lm]
    dim = max(len(J) for k0 in range(n+1) for J in combinations(range(n),k0)
              if not any(T.issubset(J) for T in supp))
    if dim: return ("positive dimension",dim)
    # Count distinct geometric points, not scheme length: the stable
    # Frobenius image of a finite F3-algebra is its reduced quotient up to isomorphism.
    basis = [zero]
    seen = {zero}
    for b in basis:
        for i in range(n):
            t = tuple(e+(j==i) for j,e in enumerate(b))
            if t not in seen and not any(all(a<=e for a,e in zip(m,t)) for m in lm):
                seen.add(t)
                basis.append(t)
    idx = {m:i for i,m in enumerate(basis)}
    A = np.zeros((len(basis),len(basis)),dtype=np.int64)
    for j,b in enumerate(basis):
        mon = s.prod(y**(3*e) for y,e in zip(Y,b))
        rem = s.Poly(G.reduce(mon)[1],*Y,modulus=3)
        for t,coef in rem.terms():
            if coef: A[idx[t],j] = int(coef)%3
    T = A.copy()
    while True:
        r = len(rref(T)[1])
        T = T@A%3
        if len(rref(T)[1]) == r: return ("finite",r)

covered = set()
for slope in (0,1):
    C = {i for i,(h,a,b,c,d) in enumerate(P) if h and c==d and (c-a-slope*b)%3==0}
    D = {i for i,(h,a,b,c,d) in enumerate(P) if h and c==d and (c+a+slope*b-1)%3==0}
    pair = pair_key(C,D)
    O = orbit(pair)
    assert covered.isdisjoint(O)
    seed = sorted(B|fixed|C|D)
    R,piv = rref(V[seed])
    free = [j for j in range(35) if j not in piv]
    K = np.zeros((len(free),35),dtype=np.int64)
    K[:,free] = np.eye(len(free),dtype=np.int64)
    K[:,piv] = -R[:,free].T%3
    K = rref(K)[0]
    Z = set(np.flatnonzero(~((V@K.T)%3).any(axis=1)).tolist())
    hasline = any(all(ix[norm(tuple((a+t*b)%3 for a,b in zip(P[i],P[j])))] in Z
                      for t in (1,2)) for i,j in combinations(Z,2))
    print("ell=a+%d*b:"%slope, "orbit",len(O),"rank",len(piv),
          "seed",len(seed),"closure",len(Z),"full line",hasline,flush=True)
    if len(piv)!=25 or hasline: continue
    covered.update(O)
    forms = [sum(int(v)*X[a]*X[b]*X[c] for v,(a,b,c) in zip(row,M) if v) for row in K]
    charts = [chart(forms,k) for k in range(5)]
    print("first nonzero coordinate x0,...,x4; geometric chart results:",charts,flush=True)
    if not any(t[0]=="positive dimension" for t in charts):
        total = sum(t[1] for t in charts if t[0]=="finite")
        print("distinct geometric points:",total,flush=True)
        if total>=40:
            print("normalized rational points:",[P[i] for i in sorted(Z)])
            print("RREF kernel, columns lexicographic triples of variable indices:",K.tolist())
print("line-free rank-25 plane pairs geometrically checked:",len(covered),"of 48")
```
