```python
# Dimension-free LP: sample the n coordinate columns iid from a law on
# {+1,-1}^k. For rows X,Y with column means u,v and correlation w, the
# expected symmetrized pair kernel is a polynomial in u,v,w. A Walsh pair
# of sizes a,b and overlap h contributes u^(a-h)*v^(b-h)*w^h.
# Thus a dual on this grid bounds EVERY n, not just the grid denominator.
import itertools as it
import numpy as np
import sympy as sp
from scipy.optimize import linprog

M = 12
def canonical(u,v,w):
    return (*min(tuple(sorted((u,v))),tuple(sorted((-u,-v)))),w)

keys = sorted({canonical(M-2*(a+b), M-2*(a+c), M-2*(b+c))
               for a in range(M+1) for b in range(M-a+1)
               for c in range(M-a-b+1)})
idx = {k:i for i,k in enumerate(keys)}

# Unordered triple pair-index multisets for every joint column law of
# denominator M. Test all four signings, not only disagreement triangles.
patterns = np.array(list(it.product((1,-1), repeat=3)),dtype=int)
tri = set()
for cuts in it.combinations(range(M+7),7):
    counts = np.diff((-1,*cuts,M+7))-1
    u = counts @ patterns
    w = patterns.T @ (counts[:,None]*patterns)
    tri.add(tuple(sorted(idx[canonical(u[i],u[j],w[i,j])]
                         for i,j in [(0,1),(0,2),(1,2)])))
T = np.array(sorted(tri))
# Five-point tests: every sign pattern on four atoms, with every possible
# positive atom mass of denominator M; repeated points are allowed.
bits = np.array(list(it.product((1,-1),repeat=4)),dtype=int)
faces = []
for m in it.combinations_with_replacement(range(1,M+1),4):
    if sum(m)!=M: continue
    u = bits @ m
    w = (bits*np.array(m)) @ bits.T
    faces.append(np.array([[idx[canonical(u[i],u[j],w[i,j])]
                            for j in range(16)] for i in range(16)]))
x,y,z = np.array(list(it.combinations_with_replacement(range(16),3))).T

def experiment(d):
    cols = [(a,b,h) for b in range(d+1) for a in range(b+1)
            if (a+b)%2==0 for h in range(a+1)]
    den = 2*M**(2*d)
    A = np.array([[(u**(a-h)*v**(b-h)+v**(a-h)*u**(b-h))*w**h *
                   M**(2*d-a-b+h) for a,b,h in cols] for u,v,w in keys],
                 dtype=np.int64)
    obj = np.array([int(a==b==1) for a,b,h in cols])
    # K(t,t,1)=1 as a polynomial identity, including at the endpoints.
    D = np.array([[int(a+b-2*h==k) for a,b,h in cols]
                  for k in range(0,2*d+1,2)])
    dr = np.array([1]+[0]*d)
    rows = [*A,*-A]
    rhs = [1]*len(rows)
    af = A/den
    seen = set()
    def solve():
        r=linprog(-obj,A_ub=np.asarray(rows)/den,b_ub=rhs,A_eq=D,b_eq=dr,
                  bounds=(None,None),method="highs-ds")
        assert r.success,r.message
        return r
    def certify(r):
        # Recover an EXACT rational dual. The inequality rows here are
        # unnormalized integers, so their dual multipliers include 1/den.
        ii=np.flatnonzero(r.ineqlin.marginals < -1e-10)
        jj=np.flatnonzero(np.abs(r.eqlin.marginals)>1e-10)
        B=sp.Matrix([rows[i].tolist() for i in ii]+[D[j].tolist() for j in jj]).T
        sol,par=B.gauss_jordan_solve(sp.Matrix(obj.tolist()))
        sol=sol.subs({v:0 for v in par})
        assert B*sol==sp.Matrix(obj.tolist()) and all(v>=0 for v in sol[:len(ii)])
        return (sum(sol[k]*den*rhs[i] for k,i in enumerate(ii))+
                sum(sol[len(ii)+k]*int(dr[j]) for k,j in enumerate(jj))),len(ii)
    def add(ids,ws,b):
        terms=tuple(sorted(zip(map(int,ids),ws)))
        if terms not in seen:
            seen.add(terms)
            rows.append(sum(s*A[i] for i,s in terms))
            rhs.append(b)
    r=solve()
    print("degree",d,"pair bound",certify(r),flush=True)
    for five in [False,True]:
        for step in range(100):
            K=af@r.x
            new=[]
            for s in [(-1,-1,-1),(-1,1,1),(1,-1,1),(1,1,-1)]:
                excess=K[T]@np.array(s)-1
                ids=np.flatnonzero(excess>1e-8)
                for j in ids[np.argsort(-excess[ids])[:20]]:
                    new.append((excess[j],T[j],s,1))
            if five:
                for F in faces:
                    G=K[F]
                    base=G[x,y]+G[x,z]+G[y,z]
                    v=G[x]+G[y]+G[z]
                    for s,t in [(1,1),(1,-1),(-1,-1)]:
                        costs=(base[:,None,None]+s*v[:,:,None]+t*v[:,None,:]+s*t*G)
                        worst=costs.reshape(len(x),256).argmin(axis=1)
                        loss=-2-costs.reshape(len(x),256)[np.arange(len(x)),worst]
                        ids=np.flatnonzero(loss>1e-8)
                        for j in ids[np.argsort(-loss[ids])[:5]]:
                            p=(x[j],y[j],z[j],worst[j]//16,worst[j]%16)
                            b=(1,1,1,s,t)
                            pairs=list(it.combinations(range(5),2))
                            new.append((loss[j],[F[p[i],p[k]] for i,k in pairs],
                                        tuple(-b[i]*b[k] for i,k in pairs),2))
            if not new: break
            before=len(rows)
            for _,ids,s,b in sorted(new,key=lambda e:-e[0])[:100]:
                add(ids,s,b)
            if len(rows)==before: break
            r=solve()
        print("degree",d,"five" if five else "triangles","steps",step,
              "universal upper / certificate size",certify(r),
              "remaining excess",max((e[0] for e in new),default=0),flush=True)

for d in [3,4,5]:
    experiment(d)
```
