```python
import sympy as s
from itertools import product

# Integer realization attempt: replace layers 0 and/or 2 of the 9-cycle
# by regular tournaments, and omit only genuine seconds from 0 to 2.
# Uniformly omitting 1 of m targets has quotient coefficient -1+1/m.
def graph(sizes):
    blocks = []
    n = 0
    for m in sizes:
        blocks.append(list(range(n,n+m)))
        n += m
    F = [set() for _ in range(n)]
    for i, block in enumerate(blocks):
        m = len(block)
        for t, a in enumerate(block):
            F[a].update(blocks[(i+1)%9])
            F[a].update(block[(t+j)%m] for j in range(1,1+m//2))
    return blocks,F

def data(F):
    R = [a.union(*(F[j] for j in a)) for a in F]
    M = s.Matrix([[int(j in F[i])-int(j in R[i]-F[i]) for j in range(len(F))]
                  for i in range(len(F))])
    return R,M

for m0,m2 in [(1,3),(3,1),(3,3),(3,5),(5,3),(5,5),(7,7)]:
    blocks,F = graph([m0,1,m2,1,1,1,1,1,1])
    R,M0 = data(F)
    n = len(F)
    I = s.eye(n)
    one = s.ones(n,1)
    patterns = {
        "single":[(blocks[0][0],blocks[2][0])],
        "matching":[(a,blocks[2][t%m2]) for t,a in enumerate(blocks[0])],
    }
    for name,pairs in patterns.items():
        M = M0.copy()
        for a,b in pairs:
            assert M[a,b]==-1
            M[a,b]=0
        try:
            B=M.inv(method="DM")
        except s.matrices.exceptions.NonInvertibleMatrixError:
            print(m0,m2,name,"singular base")
            continue
        if min(B)<0:
            print(m0,m2,name,"base min",min(B))
            continue
        out=[]
        for i,j in [(4,7),(7,4)]:
            u,v=blocks[i][0],blocks[j][0]
            K,=F[v]-R[u]
            L,=(t for t in range(n) if u in F[t] and v not in R[t])
            c=1+int(v in R[u])
            assert {u,v,K,L}.isdisjoint(set(blocks[0]+blocks[2]))
            U=I[:,u].row_join(-I[:,L])
            W=(c*I[v,:]-I[K,:]).col_join(I[v,:])
            G=[q.copy() for q in F]
            G[u].add(v)
            _,N=data(G)
            for a,b in pairs:
                assert N[a,b]==-1
                N[a,b]=0
            assert M+U*W==N
            S=s.eye(2)+W*B*U
            D=S.det()
            y=(D*B-B*U*S.adjugate()*W*B)[v,:]
            assert y*N==D*I[v,:] and y[u]==B[v,u]
            out.append((D,min(y),sum(y),B[v,u]))
        print(m0,m2,name,"base min",min(B),"; (D,min y,sum y,b)",out)
```

