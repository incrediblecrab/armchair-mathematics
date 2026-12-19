```python
from itertools import combinations, permutations, product
from math import gcd, lcm
import numpy as np
import sympy as sp

def v(i):
    return np.array([(i >> j) & 1 for j in range(6)], dtype=np.int64)

per = [np.arange(6), np.array([1,0,3,2,4,5]), np.array([2,3,0,1,5,4])]
per.append(per[1][per[2]])
a,b,c = map(v,(3,22,25))
R,U = b-b[per[3]], a-a[per[2]]
B = sp.Matrix(np.column_stack([v(5),v(10),v(48),a,b,c]))
T = sp.Matrix(np.column_stack([v(5),a,b,c,R,U]))
assert abs((B.inv()*T).det()) == 1 and all(x.is_Integer for x in B.inv()*T)
def ia(S):
    assert all(x.is_Integer for x in S)
    return np.array(S.tolist(),dtype=np.int64)
G = [ia(T.inv()*T.extract(list(map(int,j)),list(range(6)))) for j in per]
sgn = [1,1,-1,-1]
for M,s in zip(G,sgn):
    assert not M[:4,4:].any() and np.array_equal(M[4:,4:],s*np.eye(2))
def orbit(y):
    return ia(T.inv()*sp.Matrix([list(y[s]) for s in per]).T).T

# An all-slope obstruction for each uncapped branch: expose one of two transitive rectangles.
for e in (1,-1):
    groups = [orbit(y) for y in [v(0),a,v(5),v(15),b,b+e*a]]
    for j,k in [(4,-e),(5,e)]:
        n = np.array([0,k,4,4,0,0])
        assert all((Z@n == (4 if j==4 else 5)).all() if i==j
                   else (Z@n < (4 if j==4 else 5)).all() for i,Z in enumerate(groups))
        print("uncapped",e,"orbit",j,"base vertices",groups[j][:,:4].tolist(),
              "fiber coordinates",groups[j][:,4:].tolist())

# Compute an exact H-representation of the capped six-dimensional seed.
V = np.unique(np.vstack([orbit(y) for y in [v(0),a,v(5),v(15),b,b+a,b+c]]),axis=0)
ix = np.array(list(combinations(range(len(V)),6)))
X = V[ix[:,1:]]-V[ix[:,0,None]]
def det5(Z):
    out = np.zeros(len(Z),dtype=np.int64)
    for s in permutations(range(5)):
        sign = (-1)**sum(s[i]>s[j] for i,j in combinations(range(5),2))
        out += sign*np.prod(Z[:,np.arange(5),s],axis=1)
    return out
A = np.column_stack([(-1)**j*det5(np.delete(X,j,axis=2)) for j in range(6)])
k = (A*V[ix[:,0]]).sum(1)
E = A@V.T-k[:,None]
pos,neg = (E<=0).all(1),(E>=0).all(1)
use = pos^neg
C = np.column_stack([A,k])[use]*np.where(pos[use],1,-1)[:,None]
C //= np.gcd.reduce(abs(C),axis=1)[:,None]
C = np.unique(C,axis=0)
A,k = C[:,:6],C[:,6]
L = A[:,4:]
print("capped seed: generators, facets",len(V),len(C),flush=True)

# Refine the direction fan to consecutive unimodular pairs. A fiber edge has
# a normal among the rows of L, so no support function changes formula inside a cone.
def cross(v,w):
    return v[0]*w[1]-v[1]*w[0]
rays = [(0,-1),(1,0),(0,1)]
for r,u in L:
    t = gcd(int(r),int(u))
    if not t:
        continue
    w = (int(u)//t,-int(r)//t)
    if w[0]<0 or (w[0]==0 and w[1]<0):
        w = (-w[0],-w[1])
    while w not in rays:
        j = next(j for j,(s,t) in enumerate(zip(rays,rays[1:]))
                 if cross(s,w)>0 and cross(w,t)>0)
        s,t = rays[j:j+2]
        rays.insert(j+1,(s[0]+t[0],s[1]+t[1]))
assert all(cross(s,t)==1 for s,t in zip(rays,rays[1:]))
print("slope fan",rays,flush=True)

# For each integral base x, find every vertex of the actual real fiber
# F_x = {(r,u): L(r,u) <= m*k-A_base*x}. Store reduced rational coordinates.
def fibers(m):
    base = np.array(list(product(*(range(int(m*l),int(m*h)+1)
                    for l,h in zip(V.min(0)[:4],V.max(0)[:4])))),dtype=np.int64)
    if m>5:
        base = base[np.logical_or.reduce([np.all(base@M[:4,:4].T==base,axis=1) for M in G[1:]])]
    rhs = m*k-base@A[:,:4].T
    keep = (rhs[:,(L==0).all(1)]>=0).all(1)
    base,rhs = base[keep],rhs[keep]
    records = []
    for i,j in combinations(range(len(L)),2):
        a,b = map(int,L[i])
        c,d = map(int,L[j])
        det = a*d-b*c
        if not det:
            continue
        r,u = d*rhs[:,i]-b*rhs[:,j], a*rhs[:,j]-c*rhs[:,i]
        if det<0:
            det,r,u = -det,-r,-u
        ok = (r[:,None]*L[:,0]+u[:,None]*L[:,1] <= det*rhs).all(1)
        if ok.any():
            r0,u0 = r[ok],u[ok]
            div = np.gcd(np.gcd(abs(r0),abs(u0)),det)
            records.append(np.column_stack([np.flatnonzero(ok),r0//div,u0//div,det//div]))
    Z = np.unique(np.vstack(records),axis=0)
    ids,starts = np.unique(Z[:,0],return_index=True)
    return base[ids],starts,Z[:,1:]
data = [fibers(m) for m in range(1,8)]
D = lcm(2,*(int(d) for _,_,Z in data for d in np.unique(Z[:,2])))
print("base-fiber counts", [len(x) for x,_,_ in data],"common residue period",D,flush=True)
prepared = []
for base,starts,Z in data:
    pts = Z[:,:2]*(D//Z[:,2,None])
    vals = np.column_stack([-q*pts[:,0]+p*pts[:,1] for p,q in rays])
    low = np.minimum.reduceat(vals,starts,axis=0)
    high = np.maximum.reduceat(vals,starts,axis=0)
    fx = [np.all(base@M[:4,:4].T==base,axis=1) for M in G]
    reflected = {}
    for p,q in product(range(2),repeat=2):
        reflected[p,q] = []
        for j in (2,3):
            drift = base[fx[j]]@G[j][4:,:4].T
            reflected[p,q].append(int(np.sum((-q*drift[:,0]+p*drift[:,1])%2==0)))
    prepared.append((low,high,fx[1],reflected))
H = np.array([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])
den = np.array([[1,-6,15,-20,15,-6,1]]+[[1,-2,-1,4,-1,-2,1]]*3).T
def multiplicities(N):
    phi = np.array([sum(den[j]*N[m-j] for j in range(min(m,6)+1)) for m in range(8)])
    phi[6:,0] = 0  # ordinary lattice h* has degree <= 5
    M = phi @ H.T
    assert (M%4==0).all()
    return M//4

# In one unimodular cone write (p,q)=i*v+j*w. Since high and low are
# separately linear there, adding D*v increases the interval count exactly
# by D times its width in direction v, independently of i,j (also on walls).
increments = []
for t in range(len(rays)):
    delta = [[0]*4]
    for lo,hi,hfix,_ in prepared:
        width = hi[:,t]-lo[:,t]
        delta.append([width.sum(),width[hfix].sum(),0,0])
    increments.append(multiplicities(np.array(delta)))
print("per D*ray multiplicity increments: ray, then degrees 2,3,4,5 as (h+,h-)")
for ray,J in zip(rays,increments):
    assert (J[:,0]==J[:,1]).all() and (J[:,2]==J[:,3]).all()
    print(ray,J[2:6,::2].tolist(),"tail",J[6:,::2].tolist())
print("increment minima",np.min(increments,axis=0).tolist(),flush=True)
for pparity in (1,0):
    results = []
    for t,(v0,w0) in enumerate(zip(rays,rays[1:])):
        for i,j in product(range(D),repeat=2):
            p,q = i*v0[0]+j*w0[0],i*v0[1]+j*w0[1]
            if p%2!=pparity or gcd(gcd(i,j),D)>1:
                continue
            N = [[1]*4]
            for lo,hi,hfix,ref in prepared:
                low = i*lo[:,t]+j*lo[:,t+1]
                high = i*hi[:,t]+j*hi[:,t+1]
                counts = high//D + (-low)//D + 1
                assert (counts>=0).all()
                N.append([counts.sum(),counts[hfix].sum(),*ref[p%2,q%2]])
            results.append((p,q,multiplicities(np.array(N))))
    Z = np.stack([r[2] for r in results])
    print("p parity",pparity,"residue samples",len(Z),"base minima",Z.min(0).tolist(),
          "base maxima",Z.max(0).tolist(),"negative representatives",
          [(p,q) for p,q,M in results if M.min()<0][:20],flush=True)
```
