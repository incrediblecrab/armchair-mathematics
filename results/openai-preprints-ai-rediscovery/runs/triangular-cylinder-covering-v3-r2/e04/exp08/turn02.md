```python
import itertools, math
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, coo_matrix, hstack, vstack, csr_matrix, eye

# Necessary LP using outer boxes, not an atomic approximation.
# In (a,b) the saturated marginal has probability density 4.
# H = E[x^2|a,b] - G, G=3s/16-s^2/4-d^2/2,
# s=a+b, d=(a-b)/2. H is concave/nonnegative by the tilted tests,
# after subtracting the affine interpolant of the quadratic at the vertices.
# Its triangle average is 1/192, so by integrating the vertex cones at a
# maximum, H <= 3/192. Full-bin H averages are concave under translation.
def test(N):
    pairs=[(i,j) for i in range(N) for j in range(i,N-i)]
    pi={p:i for i,p in enumerate(pairs)}
    ip=[p for p in pairs if sum(p)<=N//2-2]
    hi={p:i for i,p in enumerate(ip)}
    cells=[]
    for S in (N-1,N-2,N-3):
        for i in range(S//4+1):
            for j in range(i,(S-i)//3+1):
                for k in range(j,(S-i-j)//2+1):
                    cells.append((i,j,k,S-i-j-k))
    # No coordinate-plane atoms: every pair marginal is area dominated.
    # All cells have sum of floors N-1,N-2 or N-3 up to such null sets.
    nc=len(cells); nh=len(ip); nv=nc+nh
    A=lil_matrix((len(pairs),nv))
    L=lil_matrix((nh,nv)); U=lil_matrix((nh,nv))
    for ci,c in enumerate(cells):
        for m,n in itertools.combinations(range(4),2):
            p=(c[m],c[n])
            # probability of this unordered label selection with a fixed
            # orientation when p is not diagonal
            w=1/(6 if p[0]==p[1] else 12)
            A[pi[p],ci]+=w
            if p in hi:
                k,l=[c[t] for t in range(4) if t!=m and t!=n]
                L[hi[p],ci]+=w*(max(l-k-1,0)/(2*N))**2
                U[hi[p],ci]+=w*((l-k+1)/(2*N))**2
    g=[]
    for e,(i,j) in enumerate(ip):
        s=(i+j+1)/N; d=(i-j)/(2*N)
        # Exact rectangle average of G
        g.append(3*s/16-s*s/4-d*d/2-1/(16*N*N))
        L[e,nc+e]=-1; U[e,nc+e]=-1
    cur=[]
    for i,j in ip:
        for di,dj in [(1,0),(0,1),(1,1),(1,-1),(1,2),(2,1),(1,-2),(2,-1)]:
            p=tuple(sorted((i-di,j-dj))); q=tuple(sorted((i+di,j+dj)))
            if p in hi and q in hi:
                cur.append((hi[p],hi[q],hi[(i,j)]))
    C=lil_matrix((len(cur),nv))
    for e,(u,v,w) in enumerate(cur):
        C[e,nc+u]+=1; C[e,nc+v]+=1; C[e,nc+w]-=2
    A=A.tocsr()
    # Minimize a common upper bound on H rather than just testing feasibility.
    # Negative optimum impossible, optimum >1/64 would reject a sharp measure.
    ub=vstack([A,L.tocsr(),-U.tocsr(),C.tocsr(),
               hstack([csr_matrix((nh,nc)),eye(nh)])],format="csr")
    ub=hstack([ub, np.r_[np.zeros(ub.shape[0]-nh),-np.ones(nh)][:,None]],format="csr")
    eq=vstack([A[[pi[p] for p in ip]],csr_matrix(np.r_[np.ones(nc),np.zeros(nh)][None,:])],format="csr")
    eq=hstack([eq,csr_matrix((nh+1,1))],format="csr")
    res=linprog(np.r_[np.zeros(nv),1],A_ub=ub,
                b_ub=np.r_[np.ones(len(pairs)),g,-np.array(g),np.zeros(len(cur)+nh)],
                A_eq=eq,b_eq=np.r_[np.ones(nh),N*N/4],
                bounds=(0,None),method='highs',options={'time_limit':54})
    print(N,nc,nh,res.message, (res.fun,1/64) if res.success else None,flush=True)
for N in (16,32,48,64):
    test(N)
```
