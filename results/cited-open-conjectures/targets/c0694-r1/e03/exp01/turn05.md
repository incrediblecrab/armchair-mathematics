```python
from collections import Counter
from functools import lru_cache
from math import factorial, prod, lcm
import numpy as np
import sympy as sp
from scipy.optimize import linprog

n = 16
F = factorial(n)

@lru_cache(None)
def parts(m, cap):
    if not m:
        return ((),)
    return tuple((a,)+p for a in range(min(m,cap),0,-1)
                 for p in parts(m-a,a))

P = parts(n,n)
def typ(*a):
    return tuple(sorted(a+(1,)*(n-sum(a)),reverse=True))

idx = {p:i for i,p in enumerate(P)}
identity = idx[typ()]
trans = idx[typ(2)]
def size(p):
    return F//prod(a**m*factorial(m) for a,m in Counter(p).items())

@lru_cache(None)
def hooks(beta,h):
    out=[]
    for i,b in enumerate(beta):
        t=b-h
        if t<0 or t in beta:
            continue
        crossings=sum(t<z<b for z in beta)
        out.append((tuple(sorted(beta[:i]+(t,)+beta[i+1:],reverse=True)),
                    (-1)**crossings))
    return out

@lru_cache(None)
def chi(beta,p):
    if not p:
        return 1
    return sum(sign*chi(b,p[1:]) for b,sign in hooks(beta,p[0]))

X=np.array([[chi(tuple((p[i] if i<len(p) else 0)+15-i for i in range(16)),q)
             for q in P] for p in P],dtype=object)
sizes=np.array([size(p) for p in P],dtype=object)
assert np.array_equal((X*sizes)@X.T,F*np.eye(len(P),dtype=object))
even=[i for i,p in enumerate(P) if (n-len(p))%2==0]
Y=X[:,even]
eid=even.index(identity)
dims=X[:,identity]
chars=list(dict.fromkeys(tuple(row) for row in Y[X[:,trans]==0]))
K=np.array(chars,dtype=np.int64).T
assert np.linalg.matrix_rank(K)==len(chars)
print("independent radial even kernel functions:",len(chars),flush=True)

# Seek a full rational orbit-count witness, not a local truncation:
# 120 x_O/|O| = 1 + sum b_j (chi_j(g_O)+chi_j(g_O c^{-1})).
# Both translates individually have zero transposition convolution.
# Compute the EXACT multiplicity of each joint cycle-type pair; the
# |C_c| class sum maps the first class to the second by the character table.
for cp in (typ(5),typ(4,2)):
    ci=idx[cp]
    ec=even.index(ci)
    U=Y.T@(np.array([F//d for d in dims],dtype=object)[:,None]
           *X[:,ci,None]*Y)
    assert np.all(U>=0) and np.array_equal(U,U.T)
    joint=U*sizes[even][:,None]*sizes[even][None,:]
    assert np.all(joint%(F*F)==0)
    joint=joint//(F*F)
    assert np.array_equal(np.sum(joint,axis=1),sizes[even])
    pairs=[(i,j) for i in range(len(even)) for j in range(i,len(even))
           if joint[i,j]]
    M=np.array([K[i]+K[j] for i,j in pairs],dtype=np.int64)
    pin=K[eid]+K[ec]
    assert joint[eid,ec]==joint[ec,eid]==1
    # Maximize the common probability at the two pins, subject to all
    # actual permutation densities lying between zero and one.
    res=linprog(-pin.astype(float),A_ub=np.vstack((-M,M)),
                b_ub=np.r_[np.ones(len(M)),119*np.ones(len(M))],
                bounds=[(None,None)]*len(chars),method="highs")
    assert res.success,res.message
    v=res.x
    active=[]
    for row,y in zip(M,M@v):
        if abs(y+1)<1e-6:
            active.append((row,-1))
        elif abs(y-119)<1e-6:
            active.append((row,119))
    S=sp.Matrix([a.tolist() for a,b in active])
    piv=S.T.rref()[1]
    sub=S[list(piv),:]
    r=sp.Matrix([active[i][1] for i in piv])
    solution,params=sub.gauss_jordan_solve(r)
    if params.rows:
        free=list(params)
        expr=list(solution)
        # At a nonvertex recover the solver's actual free coordinates.
        vals={t:sp.Rational(float(v[expr.index(t)])).limit_denominator(10**7)
              for t in free}
        solution=solution.subs(vals)
    den=lcm(*(int(t.q) for t in solution))
    vec=np.array([int(t*den) for t in solution],dtype=object)
    values=den+M.astype(object)@vec
    assert min(values)>=0 and max(values)<=120*den
    pinvalue=sp.Rational(den+pin.astype(object)@vec,120*den)
    print("branch",tuple(a for a in cp if a>1),"joint even-type pairs",len(pairs),
          "verified common pin density",pinvalue,"coefficient denominator",den,
          "numerators",vec.tolist(),flush=True)
    if pinvalue<1:
        # Exact dual upper bound for this restricted family only.
        w=-res.ineqlin.marginals
        G=np.vstack((-M,M))
        h=np.r_[np.ones(len(M),dtype=np.int64),119*np.ones(len(M),dtype=np.int64)]
        J=np.flatnonzero(w>1.e-10)
        C=sp.Matrix(G[J,:].T.tolist())
        d,params=C.gauss_jordan_solve(sp.Matrix(pin.tolist()))
        if params.rows:
            d=d.subs({t:0 for t in params})
        assert all(t>=0 for t in d)
        ub=(1+sum(int(h[j])*t for j,t in zip(J,d)))/120
        assert ub==pinvalue
        print("exact optimal upper bound for the two-translate ansatz:",ub,
              "dual support",len(J),flush=True)
    else:
        print("full rational pinned system feasible; integrality not implied",flush=True)
```
