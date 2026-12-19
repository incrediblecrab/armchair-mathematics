```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import itertools as it
import math
import tempfile
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

work = Path(tempfile.mkdtemp(prefix="six_alice_", dir="."))
rng = np.random.default_rng(2460401)
S = np.array([(1,) + s for s in it.product((-1, 1), repeat=5)], dtype=np.int64)

# Every cofactor of five independent sign rows is divisible by 16 and
# has magnitude at most 5^(5/2). Thus primitive coordinates are <= 3.
rays = set()
types = {}
for h in it.combinations_with_replacement(range(4), 6):
    if math.gcd(*h) != 1:
        continue
    z = S[S @ h == 0]
    if len(z) < 5 or sp.Matrix(z).rank() != 5:
        continue
    before = len(rays)
    for a in set(it.permutations(h)):
        nz = np.flatnonzero(a)
        for signs in it.product((-1, 1), repeat=len(nz)-1):
            g = list(a)
            for i, t in zip(nz[1:], signs):
                g[i] *= t
            rays.add(tuple(g))
    types[h] = len(rays)-before
R = np.array(sorted(rays), dtype=np.int64)
assert R.shape == (3254, 6)
A = abs(S @ R.T)
Ac = csc_matrix(A.astype(float))
E = np.eye(6, dtype=np.int64)
idx = {tuple(h): i for i,h in enumerate(R)}
pairs = np.array([(idx[tuple(E[i]+E[j])], idx[tuple(E[i]-E[j])])
                  for i,j in it.combinations(range(6), 2)])
pairset = {tuple(sorted(p)) for p in pairs}
print("rays:", types, "workspace:", work, flush=True)

def unit(x):
    return x / np.linalg.norm(x, axis=-1, keepdims=True)

def frame():
    return np.linalg.qr(rng.normal(size=(3,3)))[0]

def rational_rows(x, K):
    x = unit(x)
    x = x * np.where(x[:,2:] >= 0, 1, -1)
    p,q = np.rint(K*x[:,:2]/(1+x[:,2:])).astype(np.int64).T
    den = K*K+p*p+q*q
    g = np.column_stack((2*K*p, 2*K*q, K*K-p*p-q*q, den))
    g //= np.gcd.reduce(abs(g), axis=1)[:,None]
    assert np.array_equal((g[:,:3]**2).sum(axis=1), g[:,3]**2)
    return g

def draw(k):
    family = k % 5
    mode = (k//5) % 6
    if mode == 0:
        d = np.sort(rng.integers(10,101,3))[::-1].copy()
    elif mode == 1:
        d = np.array([100, rng.integers(35,101), rng.integers(1,12)])
    elif mode == 2:
        d = rng.integers(90,111,3)
    elif mode == 3:
        t = rng.integers(8,95)
        d = np.array([100,t,max(1,t+rng.integers(-4,5))])
    elif mode == 4:
        d = np.array([200,rng.integers(2,31),rng.integers(1,21)])
    else:
        d = np.ones(3, dtype=int)*37 if k%2 else rng.integers(3,201,3)
    d = d // math.gcd(*d)
    eps = 10**rng.uniform(-2.8,-0.45)
    if family in (0,1,2):
        us = []
        for j in range(3):
            th = rng.uniform(0,np.pi)
            if family == 0:
                F = np.eye(3)[:,:2]
            elif family == 1:
                az = j*np.pi/3 + rng.uniform(-0.15,0.15)
                F = np.array([[1.,0.],[0.,np.cos(az)],[0.,np.sin(az)]])
            else:
                F = frame()[:,:2]
            f,g = F @ np.array([[np.cos(th),-np.sin(th)],
                                [np.sin(th), np.cos(th)]])
            # Use columns of the rotated orthonormal frame.
            # (The assignment above would unpack rows of a 3x2 matrix.)
            us.extend(())
    return family, d, eps

# Construct the three pair starts using column, not row, unpacking.
def instance(k):
    family = k % 5
    # Draw the spectrum separately so all families use the same six regimes.
    mode = (k//5) % 6
    t = int(rng.integers(8,95))
    spectra = [
        np.sort(rng.integers(10,101,3))[::-1],
        [100,rng.integers(35,101),rng.integers(1,12)],
        rng.integers(90,111,3),
        [100,t,max(1,t+rng.integers(-4,5))],
        [200,rng.integers(2,31),rng.integers(1,21)],
        [37]*3 if (k//30)%2 == 0 else rng.integers(3,201,3)]
    d = np.array(spectra[mode], dtype=np.int64)
    d //= math.gcd(*d)
    eps = 10**rng.uniform(-2.8,-0.45)
    if family < 3:
        u = []
        for j in range(3):
            th = rng.uniform(0,np.pi)
            if family == 0:
                F = np.eye(3)[:,:2]
            elif family == 1:
                az = j*np.pi/3+rng.uniform(-0.15,0.15)
                F = np.array([[1.,0.],[0.,np.cos(az)],[0.,np.sin(az)]])
            else:
                F = frame()[:,:2]
            f,g = (F @ [[np.cos(th),-np.sin(th)],[np.sin(th),np.cos(th)]]).T
            a,b = np.linalg.norm(d*f),np.linalg.norm(d*g)
            u.extend([unit(a*f+b*g),unit(a*f-b*g)])
        u = np.array(u) + eps*rng.normal(size=(6,3))
    elif family == 3:
        phi = (1+np.sqrt(5))/2
        u = np.array([np.roll([0.,1.,t*phi], j)
                      for j in range(3) for t in (-1,1)])
        u = unit(u) @ frame() + eps*rng.normal(size=(6,3))
    else:
        u = rng.normal(size=(6,3))
    return rational_rows(u, int(rng.choice([64,128,256,512]))), d

def lp(b):
    ans = linprog(-b, A_ub=Ac, b_ub=np.ones(32), method="highs-ds")
    if not ans.success:
        raise RuntimeError(ans.message)
    assert np.max(A @ ans.x) <= 1+1e-7
    return ans

K = 2**30
def certify_unit(g,d,ans):
    # q/K is a rational dual witness. Test all square-root inequalities
    # after clearing the six row denominators and the normalization of W.
    q = np.ceil(K*(np.maximum(0.,-ans.ineqlin.marginals)+2e-8)).astype(np.int64)
    if q.sum() > K:
        return False,q
    den = math.lcm(*map(int,g[:,3]))
    X = np.array([[int(a)*int(j)*(den//int(row[3])) for a,j in zip(row,d)]
                  for row in g], dtype=object)
    rhs = ((R @ X)**2).sum(axis=1) * K**2
    lhs = (A.T @ q).astype(object)**2 * (int(d@d)*den**2)
    return bool(np.all(lhs >= rhs)),q

gs,ds,stats,certs = [],[],[],[]
vertices = {}
def retain(ans,k,b,C,perturbed):
    support = np.flatnonzero(ans.x>1e-8)
    if tuple(support) in pairset:
        return
    weights = tuple(Fraction(float(x)).limit_denominator(10**6) for x in ans.x[support])
    key = tuple(zip(map(int,support),weights))
    val = float(b[support] @ ans.x[support])
    if key not in vertices or val-C > vertices[key][1]:
        vertices[key] = (k,val-C,val,perturbed)

start = time.monotonic()
for k in range(1500):
    g,d = instance(k)
    U = g[:,:3]/g[:,3:]
    b = np.linalg.norm((R @ U)*d,axis=1)/np.linalg.norm(d)
    C = float(b[pairs].sum(axis=1).max()/2)
    ans = lp(b)
    L = float(-ans.fun)
    ok,q = certify_unit(g,d,ans)
    gs.append(g); ds.append(d); certs.append(q); stats.append((k%5,C,L,ok))
    retain(ans,k,b,C,False)
    if k%3 == 0:
        tau = (1e-5,0.002,0.015,0.05)[(k//3)%4]
        noise = rng.uniform(-1,1,len(b))
        if (k//12)%2:
            noise[pairs.ravel()] -= 1
        retain(lp(b*(1+tau*noise)),k,b,C,True)
    if time.monotonic()-start > 150:
        break

stats = np.asarray(stats)
np.savez_compressed(work/"samples.npz",R=R,S=S,G=gs,D=ds,stats=stats,q=certs)
with (work/"vertices.txt").open("x") as f:
    for key,rec in vertices.items():
        print(repr(([(i,w.numerator,w.denominator) for i,w in key],rec)),file=f)
for j,label in enumerate(("common plane","planes sharing an axis","independent planes",
                          "perturbed icosahedron","unrestricted")):
    sub = stats[stats[:,0]==j]
    gap = sub[:,2]-sub[:,1]
    print(label, "N",len(sub),"L>C+1e-8",int(sum(gap>1e-8)),
          "max(L-C)",gap.max(),"max L",sub[:,2].max(),"exact L<=1",int(sum(sub[:,3])))
print("non-CHSH vertices",len(vertices),"support sizes",dict(Counter(map(len,vertices))))
for key,rec in sorted(vertices.items(),key=lambda z:-z[1][1])[:3]:
    print("sample / L_vertex-C / value / perturbed:",rec,
          "columns:",[(R[i].tolist(),str(w)) for i,w in key])
print("saved:",work,flush=True)
```
