```python
from pathlib import Path
import sys
work=Path("/home/runner/work/_temp/w/phi_koszul__lkrztwa")
sys.path.insert(0,str(work))
from blocks import *
import sympy as sp
from sympy.external.gmpy import GROUND_TYPES
print("exact integer backend",GROUND_TYPES)
for w in [(2,2,2),(3,2,2)]:
    b=Block(w,1,(0,)*5,"all",-1)
    C,L,F,FK=(mat(cols,h) for cols,h in [(b.C,len(b.target)),(b.L,len(b.target)),
                                            (b.F,len(b.midx)),(b.FK,len(b.midx))])
    N=C.nullspace()
    FN=F*sp.Matrix.hstack(*N) if N else sp.zeros(F.rows,0)
    piv=FK.row_join(FN).rref()[1]
    inds=[i-FK.cols for i in piv if i>=FK.cols]
    ranks=(F.rank(),C.rank(),FK.rank())
    print(w,"C,F,FK shapes",C.shape,F.shape,FK.shape,"ranks F,C,FK",ranks,
          "gap",ranks[0]-ranks[1]-ranks[2],"quotient basis indices in null(C)",inds)
    for i in inds:
        print(" representative",[(b.dom[j],v) for j,v in enumerate(N[i]) if v])
    A,D=C.T,L.T
    J=list(A.rref()[1]); R=list(A[:,J].T.rref()[1])
    T=sp.zeros(A.cols)
    P=A[R,J].inv()*D[R,:]
    for i,j in enumerate(J): T[j,:]=P[i,:]
    V=sp.Matrix.hstack(*A.nullspace())
    dims=[V.cols]
    while True:
        assert (D-A*T)*V==sp.zeros(A.rows,V.cols)
        Z=V.row_join(T*V); p=Z.rref()[1]
        if len(p)==V.cols: break
        V=Z[:,list(p)]; dims.append(V.cols)
    print(" harmonic lift: pivot minor",A[R,J].det(),"stable Krylov dimensions",dims,flush=True)
for eps in [1,-1]:
    b=Block((8,7),3,(0,0,1,2),"swap",eps)
    print("G(3,4)",eps,"target,domain,active marked rows,K columns",len(b.target),len(b.dom),
          len(b.midx),len(b.K),"nnz C,F,FK",*[sum(map(len,a)) for a in [b.C,b.F,b.FK]],flush=True)
```
