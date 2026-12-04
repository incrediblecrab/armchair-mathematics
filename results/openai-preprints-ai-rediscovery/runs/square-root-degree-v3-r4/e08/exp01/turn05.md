```python
import itertools, math
from fractions import Fraction
import numpy as np
import networkx as nx
import sympy as sp
from scipy.optimize import linprog

# A cap at sqrt(7) or 3 need not rule out a winner of smaller actual
# degree. Screen every lower odd ceiling using the same orbit model.
for n, cap in [(6,7),(7,9)]:
    m=math.comb(n,2)
    edges=list(itertools.combinations(range(n),2))
    eid={e:i for i,e in enumerate(edges)}
    P=np.array([[1<<eid[tuple(sorted((p[i],p[j])))] for i,j in edges]
                for p in itertools.permutations(range(n))],dtype=np.int32)
    mult=[[] for _ in range(m+1)]
    for g in nx.graph_atlas_g():
        if len(g)!=n: continue
        E=[eid[tuple(sorted(e))] for e in g.edges()]
        mult[len(E)].append(len(np.unique(np.bitwise_or.reduce(P[:,E],axis=1,initial=0))))
    allowed=[]
    for k,S in enumerate(mult):
        a={0}
        for v in S: a |= {t+v for t in a}
        assert sum(S)==math.comb(m,k)
        allowed.append(sorted(a))
    weights=np.arange(m+1,-m,-2,dtype=np.int64)
    for d in range(1,cap,2):
        s=(d+1)//2
        nodes=list(range(s))+list(range(m-s+1,m+1))
        M=sp.Matrix([[sp.Rational(math.comb(m,k),math.comb(m,j))*
                      sp.prod(sp.Rational(k-i,j-i) for i in nodes if i!=j)
                      for j in nodes] for k in range(m+1)])
        D=math.lcm(*(int(x.q) for x in M))
        T=np.array(D*M,dtype=np.int64)
        X=np.array(list(itertools.product(*[allowed[j] for j in nodes])),dtype=np.int64)
        C=X@T.T
        for k in set(range(m+1))-set(nodes):
            C=C[np.isin(C[:,k],D*np.array(allowed[k]))]
        C//=D
        N=2*(C@weights)-(1<<m)
        best=int(N.max())
        print('vertices, degree cap, shell survivors, max lift L, crosses:',
              n,d,len(N),Fraction(best,1<<m),best**2>d*2**(2*m))

    # Odd ceilings above the requested caps: see which can be discarded
    # immediately even without orbit integrality.
    trivial=Fraction(sum(math.comb(m,k)*abs(m+1-2*k) for k in range(m+1)),1<<m)
    print('vertices, unrestricted Boolean upper bound:',n,trivial)
    for d in range(cap+2,m+1,2):
        if trivial**2<=d:
            print('remaining degrees excluded starting at',d)
            break
        B=np.array([[math.comb(k,j)*math.comb(m-k,d-j)/math.comb(m,d)
                     if j<=k and d-j<=m-k else 0 for j in range(d+1)]
                    for k in range(m+1)])
        w=np.array([math.comb(m,k)*int(weights[k])/2**m for k in range(m+1)])
        R=linprog(-(w@B),A_ub=np.vstack((B,-B)),b_ub=np.ones(2*(m+1)),
                  bounds=(None,None),method='highs')
        assert R.success
        print('higher ceiling, continuous upper estimate, threshold',d,-R.fun,math.sqrt(d))
```
