```python
from fractions import Fraction
from functools import lru_cache
from math import lcm, prod
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form

I = np.eye(6, dtype=int)
C = 2*I.copy()
for i,j in [(0,2),(2,3),(3,4),(4,5),(1,3)]:
    C[i,j] = C[j,i] = -1
S = [I - np.outer(C[:,i], I[i]) for i in range(6)]

def orbit(v, gens):
    todo = [tuple(v)]
    seen = set(todo)
    for a in todo:
        for s in gens:
            b = tuple(s @ a)
            if b not in seen:
                seen.add(b)
                todo.append(b)
    return todo

weights = orbit(I[0], S)
wi = {a:i for i,a in enumerate(weights)}
pos = [a for a in orbit(I[0], [s.T for s in S]) if min(a) >= 0]
pi = {a:i for i,a in enumerate(pos)}
roots = [C @ a for a in pos]
assert (len(weights),len(roots)) == (27,36)

def perm(m):
    return bytes(wi[tuple(m @ a)] for a in weights)

identity = bytes(range(27))
def tab(p):
    return bytes.maketrans(identity,p)

gens = [perm(s) for s in S]
gt = list(map(tab,gens))
refl = [perm(I-np.outer(r,a)) for r,a in zip(roots,pos)]
ri = {p:i for i,p in enumerate(refl)}
rt = list(map(tab,refl))
W = [identity]
words = {identity:b''}
for h in W:
    for i,t in enumerate(gt):
        k = h.translate(t)
        if k not in words:
            words[k] = words[h] + bytes([i])
            W.append(k)
assert len(W) == 51840

seen = set()
classes = []
for p in W:
    if p in seen:
        continue
    cls = [p]
    seen.add(p)
    for h in cls:
        ht = tab(h)
        for g,t in zip(gens,gt):
            k = g.translate(ht).translate(t)
            if k not in seen:
                seen.add(k)
                cls.append(k)
    classes.append((p,len(W)//len(cls)))
assert len(classes) == 25
assert sum(Fraction(1,c) for p,c in classes if all(i!=j for i,j in enumerate(p))) == Fraction(371,810)

@lru_cache(None)
def root_action(p):
    inv = identity.translate(bytes.maketrans(p,identity))
    t = tab(p)
    return tuple(ri[inv.translate(r).translate(t)] for r in rt)

@lru_cache(None)
def mask_table(p):
    a = root_action(p)
    return tuple(tuple(sum(1<<a[i+k] for k in range(6) if z>>k & 1)
                       for z in range(64)) for i in range(0,36,6))

def move(m,t):
    return (t[0][m&63] | t[1][(m>>6)&63] | t[2][(m>>12)&63] |
            t[3][(m>>18)&63] | t[4][(m>>24)&63] | t[5][m>>30])

reflection_tables = list(map(mask_table,refl))
@lru_cache(maxsize=32768)
def close(m):
    pending = m
    while pending:
        b = pending & -pending
        pending ^= b
        new = move(m,reflection_tables[b.bit_length()-1]) & ~m
        pending |= new
        m |= new
    return m

def centralizer_gens(p,c):
    if p == identity:
        return gens
    pt = tab(p)
    subgroup = {identity}
    cg,ct = [],[]
    for h in W:
        if len(subgroup) == c:
            break
        if h in subgroup or h.translate(pt) != p.translate(tab(h)):
            continue
        cg.append(h)
        ct.append(tab(h))
        todo = list(subgroup)
        for a in todo:
            for t in ct:
                b = a.translate(t)
                if b not in subgroup:
                    subgroup.add(b)
                    todo.append(b)
    assert len(subgroup) == c
    return cg

def stable_systems(p,c):
    a = root_action(p)
    cycles = []
    used = 0
    for i in range(36):
        if used>>i & 1:
            continue
        m,j = 0,i
        while not (m>>j & 1):
            m |= 1<<j
            j = a[j]
        cycles.append(m)
        used |= m
    ct = list(map(mask_table,centralizer_gens(p,c)))
    systems = [(0,[0])]
    known = {0}
    for R,_ in systems:
        for z in cycles:
            if z & R:
                continue
            r = close(R|z)
            if r in known:
                continue
            orb = [r]
            known.add(r)
            for m in orb:
                for t in ct:
                    n = move(m,t)
                    if n not in known:
                        known.add(n)
                        orb.append(n)
            systems.append((r,orb))
    assert all(move(R,mask_table(p)) == R for R,_ in systems)
    return sorted(systems,key=lambda pair:-pair[0].bit_count())

decomps = [[] for _ in pos]
for i,a in enumerate(pos):
    for j,b in enumerate(pos[:i]):
        k = pi.get(tuple(x+y for x,y in zip(a,b)))
        if k is not None:
            decomps[k].append((1<<i)|(1<<j))

def retained(R,p):
    parent = list(range(27))
    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    while R:
        b = R & -R
        R ^= b
        for i,j in enumerate(refl[b.bit_length()-1]):
            if i<j:
                parent[find(i)] = find(j)
    return all(find(i)!=find(j) for i,j in enumerate(p))

def ev(f,q):
    y = 0
    for a in reversed(f):
        y = q*y+a
    return y

def snf_diag(A):
    H = smith_normal_form(A,domain=sp.ZZ)
    return [abs(int(H[i,i])) for i in range(min(H.shape))]

E = sp.eye(6)
def index_law(R,w):
    simple = [i for i in range(36) if R>>i & 1 and
              not any((R & z)==z for z in decomps[i])]
    k = len(simple)
    D = sp.Matrix(6,k,lambda i,j:int(roots[simple[j]][i]))
    inv = snf_diag(D) if k else []
    assert all(inv)
    e = inv[-1] if k else 1
    if k == 6:
        f = (1,)
    elif not k:
        f = tuple(map(int,reversed(w.charpoly().all_coeffs())))
    else:
        ext = D.row_join(E)
        piv = ext.rref()[1]
        assert tuple(piv[:k]) == tuple(range(k))
        P = ext.extract(range(6),piv)
        V = P.inv()*w*P
        assert V[k:,:k] == sp.zeros(6-k,k)
        coeffs = V[k:,k:].charpoly().all_coeffs()
        assert all(t.is_Integer for t in coeffs)
        f = tuple(map(int,reversed(coeffs)))
    # On X/ZR the free quotient contributes det(q-w); the finite
    # torsion contributes a factor depending only on q modulo its exponent.
    factors = []
    for r in range(e):
        q = 2+(r-2)%e
        A = prod(snf_diag(D.row_join(q*E-w)))
        factor,rem = divmod(A,ev(f,q))
        assert not rem and factor>0 and prod(inv)%factor==0
        factors.append(factor)
    return f,tuple(factors)

def prepare(p,c):
    w = I
    for i in words[p]:
        w = S[i] @ w
    assert perm(w) == p
    systems = stable_systems(p,c)
    sizes,accept,laws,inc = [],[],[],[]
    for i,(R,orb) in enumerate(systems):
        sizes.append(len(orb))
        accept.append(retained(R,p))
        laws.append(index_law(R,sp.Matrix(w)))
        larger = []
        for j,(r,o) in enumerate(systems[:i]):
            if r.bit_count() > R.bit_count():
                n = sum((m&R)==R for m in o)
                if n:
                    larger.append((j,n))
        inc.append(larger)
    assert systems[-1][0] == 0 and sizes[-1] == 1
    # Express the retained count as a linear combination of the indices.
    u = [s*int(a) for s,a in zip(sizes,accept)]
    for i in reversed(range(len(u))):
        for j,n in inc[i]:
            u[j] -= n*u[i]
    period = lcm(*(len(t) for f,t in laws))
    K = []
    for r in range(period):
        coeff = [0]*7
        for mult,(f,t) in zip(u,laws):
            for j,b in enumerate(f):
                coeff[j] += mult*t[r%len(t)]*b
        K.append(tuple(coeff))
    return c,sizes,accept,laws,inc,K

data = [prepare(p,c) for p,c in classes]
target = Fraction(89,325)
def evaluate(q):
    delta = Fraction()
    for c,sizes,accept,laws,inc,K in data:
        A = [ev(f,q)*t[q%len(t)] for f,t in laws]
        M = []
        for a,larger in zip(A,inc):
            m = a-sum(n*M[j] for j,n in larger)
            assert m>=0
            M.append(m)
        assert sum(n*m for n,m in zip(sizes,M)) == A[-1]
        k = sum(n*m for n,m,ok in zip(sizes,M,accept) if ok)
        assert k == ev(K[q%len(K)],q)
        delta += Fraction(k,c*A[-1])
    return delta

d2 = evaluate(2)
assert d2 == Fraction(109708076,272449359)
print("q=2 cross-check:",d2,flush=True)
qs = [q for q in range(2,181) if len(sp.factorint(q))==1]
values = {q:(d2 if q==2 else evaluate(q)) for q in qs}
minimum = min(values.values())
print("fields:",len(qs),"minimum:",minimum,"at",[q for q in qs if values[q]==minimum],
      "below target:",[q for q in qs if values[q]<target])
print("successive decreases:",[(a,b) for a,b in zip(qs,qs[1:]) if values[a]>values[b]])
for q in [2,3,4,5,7,179]:
    print(q,values[q])
print("W-stable subsystems counted, summed over representatives:",
      sum(sum(d[1]) for d in data),"; centralizer orbits:",sum(len(d[1]) for d in data))

x = sp.symbols("x")
def poly(f):
    return sp.Poly.from_list(list(reversed(f)),gens=x,domain=sp.ZZ)

D = sp.Poly(prod(x**n-1 for n in (2,5,6,8,9,12)),x,domain=sp.ZZ)
period = lcm(*(len(d[-1]) for d in data))
nums = [sp.Poly(0,x,domain=sp.ZZ) for _ in range(period)]
print("Exact torus certificate: word, centralizer, torus order, retained polynomial by residue")
for (p,c),(_,_,_,laws,_,K) in zip(classes,data):
    if not any(any(f) for f in K):
        continue
    T = poly(laws[-1][0])
    terms = {}
    for r,f in enumerate(K):
        terms.setdefault(f,[]).append(r)
    word = ''.join(str(i+1) for i in words[p])
    print(word,c,sp.factor(T.as_expr()),"mod",len(K),
          [(rr,str(sp.factor(poly(f).as_expr()))) for f,rr in terms.items()])
    mult = (51840//c)*D.exquo(T)
    for r in range(period):
        nums[r] += mult*poly(K[r%len(K)])
den = 51840*D
assert all(Fraction(int(nums[q%period].eval(q)),int(den.eval(q)))==values[q] for q in qs)
for bound in [target,minimum]:
    cert = []
    for r,N in enumerate(nums):
        start = 2+(r-2)%period
        h = (bound.denominator*N-bound.numerator*den).shift(start)
        cert.append((r,start,all(a>=0 for a in h.all_coeffs()),int(sp.sign(h.eval(0)))))
    print("Nonnegative shifted coefficients certificate for",bound,
          "(residue, first integer >=2, pass, constant sign):",cert)
```
