```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd, lcm, prod
import numpy as np
from sympy import Matrix

# Test full-rank subsystem normalizers. In particular W(B4) has index
# only three in W(F4), making F4(2)/B4(2) worth testing separately
# from the parabolics. Distinguish certified exclusions from survivors.
def sweep(name, cartan, parameters, degrees):
    A = np.array(cartan, dtype=np.int64)
    r = len(A)
    E = np.eye(r, dtype=np.int64)
    sr, sc = [], []
    for i in range(r):
        U, V = E.copy(), E.copy()
        U[i] -= A[:, i]
        V[i] -= A[i]
        sr.append(U)
        sc.append(V)

    roots = [tuple(x) for x in E]
    cor = dict(zip(roots, roots))
    for x in roots:
        for U, V in zip(sr, sc):
            y, z = tuple(U@x), tuple(V@cor[x])
            if y not in cor:
                roots.append(y)
                cor[y] = z
            else:
                assert cor[y] == z
    ix = {x:i for i,x in enumerate(roots)}
    S = [bytes(ix[tuple(U@x)] for x in roots) for U in sr]
    nr = len(roots)
    I = bytes(range(nr))
    pad = bytes(256-nr)
    def mul(g,h):
        return h.translate(g+pad)
    def inv(g):
        v = bytearray(nr)
        for i,j in enumerate(g):
            v[j] = i
        return bytes(v)
    def closure(gens):
        todo, seen = [I], {I}
        for g in todo:
            for s in gens:
                v = mul(g,s)
                if v not in seen:
                    todo.append(v)
                    seen.add(v)
        return seen
    def conjugate(g,w):
        return mul(g,mul(w,inv(g)))
    W = closure(S)
    ws = sorted(W)
    refl = {}
    for w in ws:
        for i,s in enumerate(S):
            j = w[i]
            v = conjugate(w,s)
            assert refl.setdefault(j,v) == v
    def matrix(w):
        return np.array([cor[roots[w[i]]] for i in range(r)],dtype=np.int64).T
    mats = np.stack(list(map(matrix,ws)))
    pos = [i for i,x in enumerate(roots) if min(x)>=0]
    theta = max(pos,key=lambda i:sum(roots[i]))
    long = {w[theta] for w in ws}
    amb_cc = {}
    types = []
    for w in ws:
        if w in amb_cc:
            continue
        orb = {conjugate(g,w) for g in ws}
        j = len(types)
        types.append((w,len(orb)))
        for v in orb:
            assert v not in amb_cc
            amb_cc[v] = j
    assert len(amb_cc)==len(W)

    candidates = [(f"affine deletion {i}", [refl[theta]]+[s for j,s in enumerate(S) if j!=i])
                  for i in range(r)]
    candidates.append(("long roots only",list({refl[i] for i in long})))
    systems = []
    seen_subsystems = set()
    for label,gs in candidates:
        V = frozenset(closure(gs))
        if V==W or V in seen_subsystems:
            continue
        seen_subsystems.add(V)
        Nw = {w for w in ws if all(conjugate(w,s) in V for s in gs)}
        cosets,ci = [],{}
        for w in sorted(Nw):
            if w not in ci:
                vs = {mul(v,w) for v in V}
                idx = len(cosets)
                cosets.append(w)
                ci.update({v:idx for v in vs})
        assert len(ci)==len(Nw)
        one = ci[I]
        def qorder(w):
            z,k = w,1
            while ci[z]!=one:
                z=mul(z,w)
                k+=1
                assert k<=len(cosets)
            return k
        outside = np.array([roots[i] for i in pos if refl[i] not in V],dtype=np.int64)@A
        done = set()
        for j,n in enumerate(cosets):
            if j in done:
                continue
            done.update(ci[conjugate(w,n)] for w in cosets)
            cq = [w for w in cosets if ci[mul(w,n)]==ci[mul(n,w)]]
            exp = lcm(*(qorder(w) for w in cq))
            # The rational maximal tori of this form of the connected
            # subsystem correspond to V-conjugacy classes in the coset V*n.
            rem = {mul(v,n) for v in V}
            tor = []
            while rem:
                w = min(rem)
                orb = {conjugate(v,w) for v in V}
                assert orb<=rem
                rem-=orb
                tor.append(w)
            systems.append((label,len(V),qorder(n),len(cq),exp,outside,tor))

    for q,p in parameters:
        N = q**len(pos)*prod(q**i-1 for i in degrees)
        @lru_cache(None)
        def torus(w):
            B = Matrix(q*matrix(w)-E)
            m = abs(int(B.det()))
            cols = set(tuple(int(v)%m for v in c) for c in zip(*B.adjugate().tolist()))
            z = (0,)*r
            todo,seen = [z],{z}
            for x in todo:
                for c in cols:
                    y = tuple((v+a)%m for v,a in zip(x,c))
                    if y not in seen:
                        seen.add(y)
                        todo.append(y)
            assert len(todo)==m
            ans = []
            for x in todo:
                h = gcd(m,*x)
                ans.append((m//h,tuple(v//h for v in x)))
            return ans
        @lru_cache(None)
        def key(d,x):
            assert d**r<2**63
            v = (mats@np.array(x,dtype=np.int64))%d
            k = int((v@np.array([d**i for i in range(r)],dtype=np.int64)).argmin())
            return d,tuple(map(int,v[k]))
        mass = Counter()
        for w,c in types:
            T = torus(w)
            cnt = Counter(key(*t) for t in T)
            for k,b in cnt.items():
                mass[k]+=Fraction(b*c,len(T)*len(W))
        assert len(mass)==q**r and sum(mass.values())==1
        sizes = {k:int(N*f) for k,f in mass.items()}
        assert all(Fraction(sz,N)==mass[k] for k,sz in sizes.items())
        allroots = np.array([roots[i] for i in pos],dtype=np.int64)@A
        pure = {}
        for (d,x),sz in sizes.items():
            npos = int(np.count_nonzero((allroots@x)%d==0))
            # The block size is |s^G| times the number of unipotents of C_G(s).
            s,rem = divmod(sz,q**(2*npos))
            assert rem==0 and N%s==0
            pure[d,x] = s

        for label,vsize,twist,component,exp,outside,tor in systems:
            hit,fullhit = set(),set()
            for w in tor:
                for d,x in torus(w):
                    k = key(d,x)
                    assert k in mass
                    hit.add(k)
                    if not np.any((outside@x)%d==0):
                        # All centralizer roots lie in the subsystem, so
                        # C_G(s) is contained in it, including every unipotent.
                        fullhit.add(k)
            e = exp
            while e%p==0:
                e//=p
            absent = set()
            for k in sizes:
                d,x = k
                h = gcd(d,e)
                y = tuple((v*(e//h))%(d//h) for v in x)
                if key(d//h,y) not in hit:
                    absent.add(k)
            # If g is conjugate into the full normalizer, so is its semisimple
            # part s; s^e must then belong to the connected subsystem.
            assert not absent&hit
            L = sum(sizes[k] for k in absent)
            U = N-sum(sizes[k] for k in fullhit)-sum(pure[k] for k in hit-fullhit)
            assert 0<=L<=U<=N
            print(f"{name}({q})",label,"|W_sub|",vsize,"twist order",twist,
                  "component size",component,"delta interval",Fraction(L,N),Fraction(U,N),
                  "325L-89|G|",325*L-89*N,
                  "EXCLUDED" if 325*L>=89*N else "UNRESOLVED",flush=True)
            if 325*L<89*N:
                print("  certified missed blocks by semisimple order",
                      sorted(Counter({d:sum(sizes[k] for k in absent if k[0]==d)
                                      for d,_ in absent}).items()),
                      "orders of blocks not decided",sorted({k[0] for k in sizes
                                                             if k not in absent|fullhit}),flush=True)
        torus.cache_clear()
        key.cache_clear()

sweep("G2",[[2,-1],[-3,2]],[(3,3),(4,2),(5,5),(7,7),(8,2),(9,3)],(2,6))
sweep("F4",[[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]],
      [(2,2),(3,3),(4,2)],(2,6,8,12))
```
