```python
from itertools import product
from collections import Counter
from fractions import Fraction as F
import numpy as np

a,b,n,u,v = map(np.array, [(3,-2,1),(1,3,-2),(1,7,11),(5,-3,-2),(3,2,-5)])
Z = sorted((z for z in product(range(-3,4),repeat=3) if z > (0,0,0)),
           key=lambda z:(sum(map(abs,z)),z))
i,j,k = np.array(Z).T
ab = i[:,None]*a + j[:,None]*b
uv = i[:,None]*u + j[:,None]*v
A,N = Z.index((1,0,0)), Z.index((0,0,1))
I,J = np.triu_indices(6)
tested,passed,used = Counter(),Counter(),Counter()
unresolved = []

def visit(depth, lo, hi, tri):
    D = 2 << depth
    tested[depth] += 1
    R,S,T = np.array([(r,s,t) for r in (lo,hi) for s,t in tri]).T
    P = np.abs(D*ab[None,:,:] + k[None,:,None]*(
        R[:,None,None]+S[:,None,None]*a+T[:,None,None]*b)).sum(2).T
    Q = np.abs(R[:,None,None]*uv + (
        D*k-S[:,None]*i-T[:,None]*j)[:,:,None]*n).sum(2).T

    w = P.min(0)*Q.min(0)
    if np.any(w > 57*D*R):
        h = int(np.flatnonzero(w > 57*D*R)[0])
        print("STRICT COUNTEREXAMPLE r,s,t,p,q,product:",
              *[F(int(x),D) for x in (R[h],S[h],T[h],P[:,h].min(),Q[:,h].min())],
              F(int(w[h]),19*D*int(R[h])))
        print("minimizers:",[Z[g] for g in np.flatnonzero(P[:,h]==P[:,h].min())],
              [Z[g] for g in np.flatnonzero(Q[:,h]==Q[:,h].min())])
        raise SystemExit

    # Discard witnesses dominated at every vertex by a or n, keeping a and n.
    bp = np.flatnonzero((P < 6*D).any(1) | (np.arange(len(Z))==A))
    cq = np.flatnonzero((Q < 19*D).any(1) | (np.arange(len(Z))==N))
    p,q = P[bp],Q[cq]
    # Convexity bounds each norm by its vertex interpolant. These are
    # precisely the coefficients of twice the product in barycentric weights.
    lhs = p[:,None,I]*q[None,:,J] + p[:,None,J]*q[None,:,I]
    ok = np.argwhere((lhs <= 57*D*(R[I]+R[J])).all(2))
    if len(ok):
        g,h = ok[0]
        used[Z[bp[g]],Z[cq[h]]] += 1
        passed[depth] += 1
        return
    if depth == 7:
        unresolved.append((D,lo,hi,tri))
        return
    x,y,z = np.array(tri)
    xy,yz,zx = x+y,y+z,z+x
    for ll,hh in ((2*lo,lo+hi),(lo+hi,2*hi)):
        for tr in ((2*x,xy,zx),(xy,2*y,yz),(zx,yz,2*z),(xy,yz,zx)):
            visit(depth+1,ll,hh,tr)

ring = [(1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1)]
for h in range(8):
    visit(0,2,4,[(0,0),ring[h],ring[(h+1)%8]])
print("depth: (tested, certified)",{d:(tested[d],passed[d]) for d in sorted(tested)})
print("unresolved:",len(unresolved),"first:",unresolved[:1])
print("witness pairs (B coeffs,C coeffs):",dict(used))
```
