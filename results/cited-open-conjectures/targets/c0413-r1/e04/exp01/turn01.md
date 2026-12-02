```python
from itertools import permutations, product
from functools import lru_cache, reduce
from collections import Counter
from math import gcd, prod
import time
import numpy as np
from sympy import Matrix, ZZ, eye
from sympy.matrices.normalforms import hermite_normal_form as hnf, smith_normal_form as snf

start = time.monotonic()
G = [p for p in permutations(range(5))
     if sum(p[i] > p[j] for i in range(5) for j in range(i+1, 5)) % 2 == 0]
def compose(p, q):
    return tuple(p[i] for i in q)
ix = {p:i for i,p in enumerate(G)}
mul = [[ix[compose(p,q)] for q in G] for p in G]
inv = [r.index(0) for r in mul]
conj = [[mul[mul[g][x]][inv[g]] for x in range(60)] for g in range(60)]
h = ix[(1,0,3,2,4)]
def cyclic(g):
    a, s = 0, []
    while a not in s:
        s.append(a)
        a = mul[g][a]
    return tuple(sorted(s))
syl = sorted({cyclic(g) for g in range(60) if len(cyclic(g)) == 5})
P = {4:G, 5:[tuple(syl.index(tuple(sorted(conj[g][x] for x in s))) for s in syl)
              for g in range(60)]}
classes = sorted({tuple(sorted({conj[g][x] for g in range(60)})) for x in range(60)})
chi = [{1:6,2:-2,3:0,5:1}[len(cyclic(g))] for g in range(60)]
five = [K for K in classes if len(K)==12]
delta = [int(g in five[0])-int(g in five[1]) for g in range(60)]
def obj(rows):
    return np.array(rows, dtype=object)
def mtx(a):
    return Matrix(a.shape[0], a.shape[1], list(a.flat))
def array(m):
    return obj(m.tolist()).reshape(m.rows,m.cols)
def horbits(K, perm):
    return sorted({tuple(sorted({x,perm[x]})) for x in K})

orbs, splits, dcols, templates = [], [], [], []
for K in classes:
    O = horbits(K,conj[h])
    r = [s[0] for s in O]
    splits.append(slice(len(orbs),len(orbs)+len(O)))
    orbs.extend(O)
    # The character sum is 20 times the projector onto 3 + 3'.
    C = Matrix([[sum(chi[g] for g in range(60) if conj[inv[g]][x] in s)
                 for s in O] for x in r])
    piv = C.rref()[1]
    dcols.append(array(C[:,list(piv)]) if piv else np.zeros((len(O),0),object))
    t = [next(g for g in range(60) if conj[g][K[0]] == x) for x in r]
    Z = [g for g in range(60) if conj[g][K[0]]==K[0]]
    block = {}
    for d,p in P.items():
        I = sorted({tuple(sorted({p[g][i] for g in Z})) for i in range(d+1)})
        block[d] = [[tuple(p[g][i] for i in s) for s in I[:-1]] for g in t]
    templates.append(block)

def compress_actions(rows):
    return obj([[sum(row[g] for g in s) for s in orbs] for row in rows])
ED = compress_actions([[v[g]+v[mul[g][h]] for g in range(60)] for v in (chi,delta)])
Hpts = {d:horbits(range(d+1),p[h]) for d,p in P.items()}
@lru_cache(None)
def data(d,w):
    cols = [obj([[sum(w[i] for i in s) for s in row] for row in block[d]])
            for block in templates]
    reps = [s[0] for s in Hpts[d][:-1]]
    E = compress_actions([[w[P[d][inv[g]][i]] for g in range(60)] for i in reps])
    return cols, E, [w[i] for i in reps]

def lines(d,H):
    O = Hpts[d]
    for v in product(range(-H,H+1), repeat=len(O)):
        if sum(len(s)*a for s,a in zip(O,v)) or max(map(abs,v))!=H:
            continue
        if reduce(gcd,v,0)!=1 or next(a for a in v if a)!=abs(next(a for a in v if a)):
            continue
        yield tuple(next(a for s,a in zip(O,v) if i in s) for i in range(d+1))

@lru_cache(maxsize=16384)
def sat(shape,flat):
    # If columns of B are independent, B*c is integral iff every row
    # of B pairs integrally with c. HNF gives a basis of that row lattice.
    B = Matrix(shape[0],shape[1],flat)
    R = hnf(B.T)
    assert R.rows == R.cols == B.cols
    L = B*R.T.inv()
    assert all(x.q==1 for x in L)
    return array(L)

def smith_index(A):
    S = snf(A,domain=ZZ)
    f = [abs(int(S[i,i])) for i in range(min(S.shape)) if S[i,i]]
    return len(f),prod(f)

def run(D,w,v):
    parts = ([dcols] if D else [])
    Es, bs = ([ED],[4,0]) if D else ([],[])
    for d,line in ((4,w),(5,v)):
        if line is not None:
            cols,E,b = data(d,line)
            parts.append(cols); Es.append(E); bs.extend(b)
    E = np.vstack(Es)
    blocks, acts = [], []
    for k,sl in enumerate(splits):
        raw = np.hstack([c[k] for c in parts])
        if raw.shape[1]:
            L = sat(raw.shape,tuple(raw.flat))
            blocks.append((sl,L))
            acts.append(E[:,sl] @ L)
    A = mtx(np.hstack(acts))
    b = Matrix(bs)
    # Compress the generating matrices before taking Smith forms.
    H = hnf(A)
    Hp = hnf(H.row_join(b))
    if H.cols != Hp.cols:
        return "infinite"
    r,i = smith_index(H)
    rp,ip = smith_index(Hp)
    assert r==rp and i%ip==0
    order = i//ip
    if order != 1:
        return order

    # Recover an integral preimage using the same column operations upstairs.
    U = hnf(eye(A.cols).col_join(A))
    J = U[A.cols:,:]
    nz = [j for j in range(J.cols) if any(J[:,j])]
    coeff = U[:A.cols,nz]*J[:,nz].gauss_jordan_solve(b)[0]
    assert A*coeff==b and all(x.q==1 for x in coeff)
    u, off = [0]*60, 0
    for sl,L in blocks:
        vals = mtx(L)*coeff[off:off+L.shape[1],:]
        off += L.shape[1]
        for s,a in zip(orbs[sl],vals):
            for g in s:
                u[g] = int(a)
    square = [0]*60
    for x,p in enumerate(G):
        for y,q in enumerate(G):
            qi = tuple(q.index(i) for i in range(5))
            square[ix[compose(compose(q,p),qi)]] += u[x]*u[y]
    assert square==u and any(u) and sum(u)==0
    print("HIT: D, w4, w5 =",D,w,v)
    print("Sylow coordinates (sorted subgroups of lex permutation indices):",syl)
    print("Support (one-line, zero-based; coefficient):",
          [(G[i],a) for i,a in enumerate(u) if a])
    print("u in lex A5 order:",u)
    print("independent square:",square,"augmentation:",sum(u))
    return 1

ws, vs = [(0,None)], [(0,None)]
totals = Counter()
for height in range(6):
    if height:
        ws.extend((height,w) for w in lines(4,height))
        vs.extend((height,v) for v in lines(5,height))
    cnt = Counter()
    for a,w in ws:
        for b,v in vs:
            if max(a,b)!=height:
                continue
            for D in (False,True):
                if not D and w is None and v is None:
                    continue
                tag = ("D" if D else "")+("4" if w is not None else "")+("5" if v is not None else "")
                ans = run(D,w,v)
                cnt[tag,ans]+=1
                totals[tag,ans]+=1
                if ans==1 or time.monotonic()-start>225:
                    print("stop height",height,"cumulative counts",dict(totals),flush=True)
                    raise SystemExit
    print("complete height",height,"cumulative line counts",len(ws)-1,len(vs)-1,
          "shell results",dict(cnt),"seconds",round(time.monotonic()-start,1),flush=True)
```
