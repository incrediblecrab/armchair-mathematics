```python
from itertools import permutations, combinations, product
from collections import Counter
import numpy as np
import sympy as sp

E = tuple(range(5))
S = list(permutations(E))
A = [g for g in S if sum(g[i] > g[j] for i in E for j in range(i+1, 5)) % 2 == 0]
def mul(g,h): return tuple(g[i] for i in h)
def conj(x,g): return tuple(g[x[g.index(i)]] for i in E)

K = sorted({conj((0,2,1,4,3),g) for g in A})
h = (1,0,2,4,3)
T = [[K.index(conj(x,y)) for y in K] for x in K]
def orbits(a): return sorted({tuple(sorted({i,a[i]})) for i in range(len(a))})
O = orbits([K.index(conj(x,h)) for x in K])
P = sp.Matrix([[int(i in c) for c in O] for i in range(15)])
F = sp.Matrix([[int(g[i]==i) for g in K] for i in E])
C = [E]
for _ in range(4): C.append(mul((1,2,3,4,0),C[-1]))
Cs = sorted({tuple(sorted(conj(x,g) for x in C)) for g in A})
def six(g): return tuple(Cs.index(tuple(sorted(conj(x,g) for x in c))) for c in Cs)
def action_matrices(action):
    oh = orbits(action(h))
    anchor = next(c for c in oh if len(c)==1)
    rem = [c for c in oh if c!=anchor]
    V = sp.Matrix([[int(i in c)-len(c)*int(i in anchor) for c in rem]
                   for i in range(len(action(h)))])
    rows = [c[0] for c in rem]
    return [V.extract([action(g)[i] for i in rows],range(len(rem))) for g in K]

R4, R5 = action_matrices(lambda g:g), action_matrices(six)
def rref_solver(J,p):
    B = J.copy()%p
    d,n = B.shape
    L = np.eye(d,dtype=np.int64)
    piv = []
    for j in range(n):
        i = len(piv)
        nz = np.flatnonzero(B[i:,j])
        if not len(nz): continue
        z = i+nz[0]
        B[[i,z]] = B[[z,i]]
        L[[i,z]] = L[[z,i]]
        c = pow(int(B[i,j]),-1,p)
        B[i], L[i] = c*B[i]%p, c*L[i]%p
        v = B[:,j].copy()
        v[i] = 0
        B = (B-v[:,None]*B[i])%p
        L = (L-v[:,None]*L[i])%p
        piv.append(j)
    free = [j for j in range(n) if j not in piv]
    ker = np.zeros((p**len(free),n),dtype=np.int64)
    for i,j in enumerate(free): ker[:,j] = np.arange(len(ker))//p**i%p
    ker[:,piv] = (-ker[:,free]@B[:len(piv),free].T)%p
    return L,piv,ker

for active in (False,True):
    H = sp.ones(1,15)*P if active else F*P
    G = P*sp.Matrix.hstack(*H.nullspace())
    X = sp.symbols("x:"+str(G.cols))
    u = G*sp.Matrix(X)
    coord = [next(i for i in range(15) if u[i]==x) for x in X]
    assert all(sp.denom(t) in (1,2) for t in G)
    B4 = sum((a*b for a,b in zip(u,R4)),sp.zeros(2))-sp.eye(2)
    B5 = sum((a*b for a,b in zip(u,R5)),sp.zeros(3))-sp.eye(3)
    w = [-a for a in u]
    for i in range(15):
        for j in range(15): w[T[i][j]] += u[i]*u[j]
    eq = [w[c[0]] for c in O]
    eq += [B5.extract(i,j).det() for i in combinations(range(3),2)
           for j in combinations(range(3),2)]
    if active: eq.append(B4.det())
    def pp(z):
        f = sp.Poly(z,*X,domain=sp.QQ).clear_denoms(convert=True)[1].primitive()[1]
        return -f if f.LC()<0 else f
    polys = {pp(z) for z in eq if z.expand()!=0}
    gb = sp.groebner([f.as_expr() for f in polys],*X,order="grevlex",domain=sp.QQ)
    polys |= {pp(f.as_expr()) for f in gb.polys}
    polys = sorted(polys,key=lambda f:(len(f.terms()), f.total_degree(), str(f.as_expr())))
    # Clearing denominators from rational ideal consequences is valid for integer
    # points even at primes dividing the denominator. The free variables are
    # actual coefficients of u; reconstruction only divides by two.
    print("forced involution",h,"natural active",active,"coefficient indices",coord,
          "primitive necessary polynomials",len(polys),flush=True)
    terms = [[(int(c),tuple((i,e) for i,e in enumerate(mon) if e))
              for mon,c in poly.terms()] for poly in polys]
    def val(terms,V,M):
        y = np.zeros(len(V),dtype=np.int64)
        for c,mon in terms:
            b = c%M
            if not b: continue
            for i,e in mon:
                for _ in range(e): b = (b*V[:,i])%M
            y += b
        return y%M
    def gradient(terms,v,p):
        g = [0]*len(v)
        for c,mon in terms:
            for j,e in mon:
                b = c*e
                for i,k in mon: b = b*pow(int(v[i]),k-int(i==j),p)%p
                g[j] += b
        return [t%p for t in g]
    for p in (3,5,7):
        n = len(X)
        pw = p**np.arange(n)
        seeds = []
        for start in range(0,p**n,16384):
            V = np.arange(start,min(start+16384,p**n))[:,None]//pw%p
            for t in terms:
                V = V[val(t,V,p)==0]
                if not len(V): break
            seeds.extend(v for v in V if np.any(v))
        # The centralizer of h acts on the exact necessary locus. Some primitive
        # generators need not define a stable modular locus at a bad prime;
        # use every conjugate equation by discarding incomplete modular orbits.
        Gmod = np.array(2*G,dtype=np.int64)*pow(2,-1,p)%p
        acts = [[K.index(conj(x,g)) for x in K] for g in S if conj(h,g)==h]
        remain = {tuple(map(int,v)) for v in seeds}
        original = set(remain)
        orbs = []
        while remain:
            v = np.array(min(remain))
            pv = Gmod@v%p
            orb = {tuple(map(int,pv[np.array(a)[coord]])) for a in acts}
            remain -= orb
            if orb <= original: orbs.append((v,len(orb)))
        print(" p",p,"nonzero seeds",len(seeds),"stable seed orbits",len(orbs),
              "stable seeds",sum(s for _,s in orbs),flush=True)
        hist = Counter()
        for v,sz in orbs:
            J = np.array([gradient(t,v,p) for t in terms])
            L,piv,ker = rref_solver(J,p)
            U = v[None,:]
            counts = [1]
            M = p
            while M < p**4 and len(U) and len(U)*len(ker)<=25000:
                children = []
                for start in range(0,len(U),128):
                    V = U[start:start+128]
                    W = np.column_stack([val(t,V,M*p) for t in terms])
                    assert np.all(W%M==0)
                    R = ((-W//M)@L.T)%p
                    ok = ~np.any(R[:,len(piv):],axis=1)
                    if np.any(ok):
                        Y = np.zeros((sum(ok),n),dtype=np.int64)
                        Y[:,piv] = R[ok,:len(piv)]
                        children.append((V[ok,None,:]+M*((Y[:,None,:]+ker[None,:,:])%p)).reshape(-1,n))
                U = np.concatenate(children) if children else np.empty((0,n),dtype=np.int64)
                M *= p
                counts.append(len(U))
            hist[tuple(counts)] += sz
        print(" seed counts by lift profile (individual representative before stabilizer quotient):",
              dict(hist),flush=True)
```
