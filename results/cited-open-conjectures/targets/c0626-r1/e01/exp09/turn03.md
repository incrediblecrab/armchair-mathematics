```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
from collections import Counter
import numpy as np
import time

start = time.monotonic()
V = list(product(range(3), repeat=2))
def edges3(B):
    E = {(0,0,0)}
    for j in B:
        x,y = V[j]
        E |= {((s-x)%3,(v+y)%3,h+1) for s,v,h in E}
    return sorted(E)

A = list(combinations_with_replacement(range(9),4))
C = list(combinations_with_replacement(range(9),5))
CM = np.array([sum(1<<(9*h+3*s+v) for s,v,h in edges3(B)) for B in C],np.uint64)
def powers(B):
    E = edges3(B)
    P = [[int(i==j) for i in range(3) for j in range(3)]]
    for _ in range(32):
        row = [0]*9
        for s,v,h in E:
            for i in range(3):
                row[3*i+v] |= P[-1][3*i+s]<<h
        P.append(row)
    return P
P = [powers(B) for B in A]
D = 69
M = (1<<64)-1
mask = (1<<(D+1))-1
@lru_cache(None)
def reverse(x):
    return int(f"{x & mask:070b}"[::-1],2)
def split(vals):
    return tuple(np.array([[(v>>shift)&M for v in row] for row in vals],np.uint64
                         ).reshape(-1,3,3) for shift in (0,64))
bad = tested = 0
for a in range(1,33):
    b = 33-a
    l,h = split([p[a] for p in P])
    R,H = split([[reverse(v) for v in p[b]] for p in P])
    ok = np.zeros((len(A),len(A)),bool)
    for j in range(3):
        ok |= ((l[:,0,j,None]&R[:,j,0]) | (h[:,0,j,None]&H[:,j,0])) != 0
    i,j = np.nonzero(~ok)
    tested += len(A)**2*len(C)
    if not len(i): continue
    L,U,R,H = l[i],h[i],R[j],H[j]
    profile = np.zeros(len(i),np.uint64)
    for k in range(1,6):
        lo,hi = (R>>k)|(H<<(64-k)),H>>k
        for s,v in product(range(3),repeat=2):
            ok = np.any(((L[:,v,:]&lo[:,:,s])|(U[:,v,:]&hi[:,:,s]))!=0,axis=1)
            profile |= ok.astype(np.uint64)<<(9*k+3*s+v)
    for key,n in zip(*np.unique(profile,return_counts=True)):
        bad += int(n)*int(np.count_nonzero((CM&key)==0))
print("Ternary r=34 exhaustive tests, zeros:",tested,bad,flush=True)
print("Together with +18/+36 inclusion from base <=2: any r>=43 has a run >=21,"
      " reducible by 18 with both runs nonempty.",flush=True)

# For each balanced quaternary motif compute both the ordinary closing paths
# and those with a reusable 8-site, 24-term, H=0 loop at the defect boundary.
terms = [(1,0,0),(-1,0,1),(1,1,0),(-1,-1,1)]
@lru_cache(None)
def options(B):
    E = {(0,0,0,0)}
    for (x,y,d),n in zip(terms,B):
        for _ in range(n):
            E |= {((s+x)%4,(v+y)%4,(h+d)%4,k+1) for s,v,h,k in E}
    return sorted(E)
Q = [(a,a,3-a,3-a) for a in range(4)]
C4 = [(a,b,c,7-a-b-c) for a in range(8) for b in range(8-a) for c in range(8-a-b)]
keys = sorted(set.union(*(set(options(c)) for c in C4)))
inc = np.array([[k in options(c) for c in C4] for k in keys],np.int16)
T = np.arange(4)
# t, outgoing, H, initial, motif number
I = np.zeros((4,4,4,4,1),np.uint64)
for s in range(4):
    I[:,s,0,s,:] = 1

def step(old,B):
    new = np.zeros_like(old)
    cache = {}
    for x,y,d,k in options(B):
        if (x,d) not in cache:
            cache[x,d] = np.roll(old[T,(-T-x)%4],d,axis=1)
        new[:,y] |= cache[x,d]<<k
    return new

tot = zeros = no_pump = 0
hist = Counter()
ex = []
for prefix in product(range(4),repeat=3):
    cur = I
    for j in prefix:
        cur = step(cur,Q[j])
    for _ in range(5):
        cur = np.concatenate([step(cur,b) for b in Q],axis=-1)
    n = cur.shape[-1]
    loop = np.stack([((cur[:,y,0,y]>>24)&1)!=0 for y in range(4)],axis=1)
    F = np.empty((n,len(keys)),np.int16)
    FP = np.empty_like(F)
    for j,(x,y,d,k) in enumerate(keys):
        can = ((cur[T,(-T-x)%4,(T-d)%4,y]>>(28-k))&1)!=0
        F[:,j] = can.any(axis=0)
        FP[:,j] = (can&loop[:,y]).any(axis=0)
    viable, repeatable = F@inc, FP@inc
    tot += viable.size
    zeros += int(np.count_nonzero(viable==0))
    no_pump += int(np.count_nonzero(repeatable==0))
    hist.update(map(int,repeatable.min(axis=1)))
    if len(ex)<4:
        for i,j in zip(*np.nonzero(repeatable==0)):
            word = prefix+tuple((int(i)//4**k)%4 for k in range(5))
            ex.append((word,C4[j],int(viable[i,j])))
            if len(ex)>=4: break
    if (time.monotonic()-start>215 and prefix!=(3,3,3)) or zeros:
        print("stopping after prefix",prefix,flush=True)
        break
print("Quaternary balanced m=1 cases,zeros,cases lacking all-m pump certificate:",
      tot,zeros,no_pump,"motif histogram minimum pumpable closing options:",sorted(hist.items()),
      "unpumpable samples:",ex,"seconds:",round(time.monotonic()-start,1),flush=True)
```
