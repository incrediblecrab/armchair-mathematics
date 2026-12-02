```python
from pathlib import Path
from collections import deque, Counter
import numpy as np
from random import Random

# Six-dimensional G2(4) module: coordinates u1,u2,u3,v1,v2,v3.
# The long roots act on 3 + 3*, and a short root has one t^2 entry.
rng = Random(20261202)
qmul = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=np.uint8)
wt = 4**np.arange(6)
V = ((np.arange(4096)[:,None] // wt) % 4).astype(np.uint8)
def keys(V):
    return V.astype(int) @ wt
canon = np.minimum.reduce([keys(qmul[t,V]) for t in (1,2,3)])
P = np.unique(canon[1:])
lookup = np.searchsorted(P,canon)
X = V[P]
I = np.arange(len(P),dtype=np.int16)
def perm(Y):
    p = lookup[keys(Y)].astype(np.int16)
    assert np.array_equal(np.sort(p), I)
    return p
A = []
for t in (1,2):
    Y = X.copy()
    Y[:,0] ^= qmul[t,X[:,1]]
    Y[:,4] ^= qmul[t,X[:,3]]
    A.append(perm(Y))
    Y = X.copy()
    Y[:,0] ^= qmul[qmul[t,t],X[:,3]]
    Y[:,4] ^= qmul[t,X[:,2]]
    Y[:,5] ^= qmul[t,X[:,1]]
    A.append(perm(Y))
A.extend([perm(X[:,[1,2,0,4,5,3]]),perm(X[:,[3,4,5,0,1,2]])])
def set_orbit(seed, gens, limit):
    rows = [np.sort(np.array(seed,dtype=np.int16))]
    pos = {rows[0].tobytes():0}
    maps = [[] for _ in gens]
    for row in rows:
        for i,p in enumerate(gens):
            v = np.sort(p[row])
            k = v.tobytes()
            if k not in pos:
                pos[k] = len(rows)
                rows.append(v)
                if len(rows)>limit: return None
            maps[i].append(pos[k])
    return np.array(rows), np.array(maps,dtype=np.int16), pos
# The other maximal parabolic acts on the hexagon lines.
line = [lookup[k] for k in (1,256,1+256,1+2*256,1+3*256)]
L, B, lpos = set_orbit(line,A,1365)
print("hexagon points and lines",len(P),len(L),flush=True)

def point_orbit(a, gens):
    got = {int(a)}
    todo = list(got)
    for x in todo:
        for p in gens:
            y = int(p[x])
            if y not in got:
                got.add(y); todo.append(y)
    return got
def orbits(gens):
    left = set(range(len(gens[0])))
    ans = []
    while left:
        orb = point_orbit(min(left),gens)
        ans.append(np.array(sorted(orb),dtype=np.int16))
        left -= orb
    return ans
def random_word():
    w = tuple(rng.randrange(len(A)) for _ in range(65))
    p = I
    for i in w: p = A[i][p]
    return w,p
def cycle_length(p,x):
    y = int(p[x]); d = 1
    while y!=x:
        y = int(p[y]); d+=1
    return d
def j2_possible(p):
    return all(cycle_length(p,i) in (1,2,3,4,5,6,7,8,10,12,15)
               for i in (0,1,2,4,8,16,32,64,128,256,512,1024))
pool = []
for _ in range(800):
    w,p = random_word()
    if j2_possible(p): pool.append((w,p))
for attempt in range(50000):
    (w,p),(v,r) = rng.sample(pool,2)
    if not j2_possible(p[r]) or not j2_possible(p[p[r]]) or not j2_possible(r[r[p]]):
        continue
    K = [p,r]
    lens = orbits(K)
    for S in lens:
        if len(S)!=315: continue
        result = set_orbit(S,A,416)
        if result is not None and len(result[0])==416: break
    else: continue
    break
else: raise RuntimeError("no index-416 set stabilizer found")
T,C,tpos = result
print("index-416 orbit found on trial",attempt,"point suborbits",list(map(len,lens)),flush=True)
def evalword(gs,w):
    p = np.arange(len(gs[0]),dtype=np.int16)
    for i in w: p=gs[i][p]
    return p
print("K orbits on 416:",list(map(len,orbits([evalword(C,z) for z in (w,v)]))))
print("K orbits on 1365 lines:",list(map(len,orbits([evalword(B,z) for z in (w,v)]))))
assert sorted(map(len,orbits([evalword(C,z) for z in (w,v)])))==[1,100,315]
# A self-contained reconstruction record, also useful if files do not persist.
print("J2 generator words (zero-based A indices):",
      ''.join(map(str,w)), ''.join(map(str,v)))
out = Path("suz1782_experiment_data.npz")
if out.exists(): raise FileExistsError(out)
np.savez_compressed(out,A=np.array(A),B=B,C=C,L=L,T=T,w=w,v=v)
print("Saved point, line and index-416 permutations.")
```
