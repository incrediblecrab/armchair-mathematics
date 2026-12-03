```python
import itertools, math
from collections import defaultdict, Counter
from fractions import Fraction as Q
from functools import lru_cache
import numpy as np
import sympy as sp
from scipy.optimize import minimize

def cube(n):
    x = np.arange(1 << n)
    b = (x[:, None] >> np.arange(n)) & 1
    w = b.sum(1)
    W = 1 - 2*(w[x[:, None] & x[None, :]] % 2)
    perms = np.array([b[:, p] @ (1 << np.arange(n))
                      for p in itertools.permutations(range(n))])
    actions = (perms[:, None, :] ^ x[None, :, None]).reshape(-1, len(x))
    return x, b, w, W, actions

x4, _, w4, W4, act4 = cube(4)
x, bits, w, W, act5 = cube(5)
def reps5():
    tab = ((np.arange(65536)[:, None] >> x4) & 1) @ W4
    groups = defaultdict(list)
    for c in np.flatnonzero(tab[:, -1] == 0):
        groups[tuple(tab[c, w4 == 3])].append(int(c))
    seen4, seen5 = set(), set()
    for c in range(65536):
        if c in seen4 or tab[c, -1]: continue
        orb = ((c >> x4) & 1)[act4] @ (1 << x4)
        seen4.update(orb); seen4.update(65535-orb)
        for t in groups[tuple(tab[c, w4 == 3])]:
            v = c | (t << 16)
            if v in seen5: continue
            orb = ((v >> x) & 1)[act5] @ (1 << x)
            seen5.update(orb); seen5.update(2**32-1-orb)
            s = np.flatnonzero(((v >> x) & 1) @ W)
            if max(w[s], default=0) == 3 and np.bitwise_or.reduce(s) == 31:
                yield v

m = sp.Symbol('m')
@lru_cache(None)
def isol(c):
    if not any(c): return None
    h = sp.Poly(sum(int(z)*m**i for i,z in enumerate(c)), m)
    out = []
    for (a,b), _ in h.intervals(eps=sp.Rational(1,2**32)):
        a,b = Q(a),Q(b)
        if -1 < a <= b < 1: out.append((a,b))
        else:
            assert b <= -1 or a >= 1
    return out

def certifier(A):
    A = np.asarray(A, dtype=int)
    k,n = A.shape
    def make(h):
        q = h @ A
        den = math.lcm(*(int(t) or 1 for t in q))
        return (tuple(den*int(h.sum())//int(t) if t else 0 for t in q),
                tuple(i for i,t in enumerate(q) if not t), den)
    recipes = {make(np.ones(k, dtype=int))}
    for i in range(k):
        h = np.zeros(k, dtype=int); h[i] = 1
        recipes.add(make(h))
        for t in (1,k,3*k,15*k):
            h = np.ones(k, dtype=int); h[i] += t
            recipes.add(make(h))
        for j in range(i):
            h = np.zeros(k, dtype=int); h[i] = h[j] = 1
            recipes.add(make(h))
    @lru_cache(None)
    def check(v):
        D = math.lcm(*(t.denominator for t in v))
        z = tuple(int(abs(t)*D) for t in v)
        if sum(z) <= D: return True  # all five coordinates relevant
        zz = tuple(t*t for t in z)
        if sum(zz) > D*D or sum(z)**2 > 3*D*D: return False
        def ok(recipe):
            c,missing,L = recipe
            return (not any(z[i] for i in missing) and
                    sum(u*t for u,t in zip(c,zz)) <= L*D*D)
        if any(ok(r) for r in recipes): return True
        inds = [i for i in range(n) if z[i]]
        B = A[:,inds]
        g = np.array([z[i]/D for i in inds])
        def fg(h):
            q = np.maximum(h @ B, 1.e-14)
            return (g*g) @ (1/q), -B @ ((g/q)**2)
        r = minimize(fg, np.full(k,1/k), jac=True, method='SLSQP',
            constraints=[dict(type='eq',fun=lambda h:h.sum()-1,
                              jac=lambda h:np.ones(k))],
            bounds=[(0,1)]*k, options={'ftol':1e-12,'maxiter':80})
        if r.fun > 1+1.e-8: return False
        for scale in (10**4,10**8):
            h = np.maximum(0,np.rint(r.x*scale)).astype(np.int64)
            if h.sum():
                rcp = make(h)
                if ok(rcp):
                    recipes.add(rcp)
                    return True
        return False
    return check

def ctrl(T,a,b):
    # Middle Bernstein control of a quadratic; a=b gives point evaluation.
    return tuple((u + v*((a+b)/2) + z*a*b)/32 for u,v,z in T)

def identity_max(T):
    best = Q(0)
    for sig in itertools.product((-1,1), repeat=5):
        u,v,z = [sum(s*t[j] for s,t in zip(sig,T)) for j in range(3)]
        best = max(best,Q(u-v+z,32),Q(u+v+z,32))
        if z<0 and abs(v)<-2*z:
            best=max(best,(u-Q(v*v,4*z))/32)
    return best

stats = Counter()
failed = []
umax = Q(0)
uwho = None
for code in reps5():
    stats['NPN representatives'] += 1
    spec = W @ (1-2*((code >> x) & 1))
    sup = list(map(int,np.flatnonzero(spec)))
    masks = [s for s in sup if s and not any(s!=t and s&t==s for t in sup)]
    check = certifier(bits[masks])
    for flip in range(32):
        for out in (1,-1):
            V = spec*W[flip]*out
            c = tuple(int(V[w==j].sum()) - (32 if j==1 else 0) for j in range(4))
            roots = isol(c)
            if roots == []: continue
            T = tuple(tuple(int(V[(w==j)&(bits[:,i]==1)].sum()) for j in (1,2,3))
                      for i in range(5))
            active = sum(1<<i for i,t in enumerate(T) if any(t))
            onebag = any((s & active)==active for s in masks)
            # At any fixed point biased Parseval gives sum_i g_i^2 <= 1.
            identity = roots is None
            if identity: roots = [(Q(-1),Q(1))]
            for a,b in roots:
                typ = 'identity' if identity else 'isolated'
                stats[typ] += 1
                U = identity_max(T) if identity else max(
                    sum(map(abs,ctrl(T,h,j))) for h,j in ((a,a),(a,b),(b,b)))
                if U>umax:
                    umax,uwho = U,(hex(code),flip,out,str(a),str(b))
                if onebag:
                    stats[typ+' one bag'] += 1
                    continue
                def certify(a,b,depth):
                    if all(check(ctrl(T,h,j)) for h,j in ((a,a),(b,b),(a,b))):
                        return True
                    if not identity or depth==8: return False
                    mid=(a+b)/2
                    return certify(a,mid,depth+1) and certify(mid,b,depth+1)
                if certify(a,b,0): stats[typ+' convex certificates'] += 1
                else:
                    stats[typ+' unresolved'] += 1
                    if len(failed)<12:
                        failed.append((hex(code),flip,out,typ,str(a),str(b),T,masks))
print(stats)
print("rigorous maximum upper bound on unweighted gain:",umax,uwho,
      "strictly below sqrt(3):",umax**2<3)
print("first unresolved weighted cases:",failed)
```
