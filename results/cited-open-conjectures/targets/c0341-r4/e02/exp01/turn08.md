```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Is the control itself extremal throughout the edit neighborhood?
# Test the SAME seam law on every cap, now at 68:31 rather than 11:5.
start = monotonic()
E = [(4*i+j,4*i+(j+1)%4) for i in range(3) for j in range(4)]
for i in range(2):
    E += [(4*i+j,4*i+4+j) for j in range(4)]
    E += [(4*i+(j+1)%4,4*i+4+j) for j in range(4)]
E.append((9,11))
base = np.array([1]*4+[11,11,3,3,11,1,11,3,3,2,1,5,9,1,11,7,1,1,11,1,1,1,1,9,1])
ell0 = 2-base%2
B = tuple(map(int,(base[4:28]-ell0[4:28])//2))
U = tuple(map(int,(11-ell0[4:28])//2))
N = 5
adj = [[] for _ in range(12)]
for i,(a,b) in enumerate(E):
    adj[a].append((b,i)); adj[b].append((a,i))
raw = {}
def walk(s,u,first,vis,cost,m):
    for v,i in adj[u]:
        d = cost+int(base[i])
        if d>11+2*N: continue
        n = m | ((1<<(i-4)) if 4<=i<28 else 0)
        if v==s and first<u and d%2:
            raw[n] = min(raw.get(n,d),d)
        elif v>s and not (vis>>v)&1:
            walk(s,v,v if first<0 else first,vis|1<<v,d,n)
for s in range(12): walk(s,s,-1,1<<s,0,0)
C = [(tuple(j for j in range(24) if m>>j&1),(d-13)//2) for m,d in raw.items()]
assert all(slack>=0 for _,slack in C)

def repairs(dec):
    x = list(B)
    for i in dec: x[i]-=1
    allowed = set(range(24))-set(dec)
    needs = {}
    for c,slack in C:
        v = sum(B[i]-x[i] for i in c)-slack
        if v<=0: continue
        z = tuple(i for i in c if i in allowed and x[i]<U[i])
        if sum(U[i]-x[i] for i in z)<v: return ()
        needs[z] = max(needs.get(z,0),v)
    H = []
    for z,v in sorted(needs.items(),key=lambda z:len(z[0])):
        if not any(set(h)<=set(z) and r>=v for h,r in H): H.append((z,v))
    seen,sol = set(),[]
    orig = tuple(x)
    def dfs():
        key = tuple(x)
        if key in seen: return
        seen.add(key)
        violations = []
        tight = set()
        for c,r in H:
            a = sum(x[i]-orig[i] for i in c)-r
            if a<0:
                choices = [i for i in c if x[i]<U[i]]
                if not choices: return
                violations.append(choices)
            elif a==0: tight.update(c)
        if not violations:
            if all(x[i]==orig[i] or i in tight for i in allowed): sol.append(key)
        else:
            for i in min(violations,key=len):
                x[i]+=1; dfs(); x[i]-=1
    dfs()
    return sorted(sol)

def exact(arr):
    q = [F(float(t)).limit_denominator(10**6) for t in arr]
    D = lcm(*(v.denominator for v in q))
    return D,np.array([int(D*v) for v in q],dtype=object)

ids0 = np.arange(4096)
# No empty seam mask: 68-2*31-3-3=0.
ids0 = ids0[np.isin(ids0%16,[1,2,4,8,5,10]) & (((ids0>>9)&(ids0>>11)&1)==0)]
V = (ids0[None,:]>>np.arange(12)[:,None])&1
Z = np.array([V[a]*V[b] for a,b in E])
eq = np.vstack((np.ones(len(ids0),int),V,V[0]*V[2],V[1]*V[3]))
rhs = np.array([68]+[31]*12+[28,28])
odd = base%2
bits = [[0]*6 for i in B]
nw = 0
lp = 0
largestD = 0
fail = []
def cert(x):
    global nw,lp,largestD
    ok = (1<<nw)-1
    for i,t in enumerate(x):
        ok &= bits[i][t]
        if not ok: break
    if ok: return True
    L = ell0.copy()
    L[4:28] += 2*np.array(x)
    ids = np.flatnonzero(~Z[L==1].any(axis=0))
    active = np.flatnonzero((L>1)&(6*(L//2)<31))
    H = Z[active][:,ids]*(2*odd[active]-1)[:,None]
    h = 6*(L[active]//2)-31*(1-odd[active])
    Q = eq[:,ids]
    obj = ((2*odd-1)[:,None]*Z[:,ids]*(L>1)[:,None]).sum(axis=0)
    r = linprog(obj,A_eq=Q,b_eq=rhs,A_ub=H,b_ub=h,method='highs-ds')
    lp+=1
    if not r.success:
        assert r.status==2,r.message
        # Certify a failed fixed profile by an exact Farkas separator.
        G = np.vstack((Q,-Q,H))
        b = np.r_[rhs,-rhs,h]
        dual = linprog(np.zeros(len(b)),A_ub=np.vstack((-G.T,b)),
                       b_ub=np.r_[np.zeros(len(ids)),-1],method='highs-ds')
        assert dual.success,dual.message
        T,w = exact(dual.x)
        assert np.all(w>=0) and np.all(w@G>=0) and w@b<0
        fail.append((L.tolist(),int(w@b)))
        return False
    nz = np.flatnonzero(r.x>0)
    D,w = exact(r.x[nz])
    largestD = max(D,largestD)
    assert np.all(w>=0) and np.array_equal(Q[:,nz]@w,D*rhs)
    ov = Z[:,ids[nz]]@w
    ceil = lambda a:(int(a)+6*D-1)//(6*D)
    req = [2*ceil(z)+1 if t%2 else max(2,2*ceil(31*D-z)) for t,z in zip(L,ov)]
    assert np.all(req<=L)
    if nw==0:
        print("control 68q:31q primal, q =",D,"(core mask, multiplicity):",
              [(int(m),int(a)) for m,a in zip(ids0[ids[nz]],w)],flush=True)
    b = 1<<nw
    nw+=1
    for i,t in enumerate(req[4:28]):
        for n in range((t-int(ell0[4+i]))//2,6): bits[i][n]|=b
    return True

for n in range(N+1):
    stats = Counter()
    complete = True
    for d in combinations_with_replacement([i for i,t in enumerate(B) if t],n):
        if any(d.count(i)>B[i] for i in set(d)): continue
        if monotonic()-start>228: complete=False; break
        sol = repairs(d)
        stats["decrement multisets"]+=1
        stats["minimal caps"]+=len(sol)
        for x in sol:
            if cert(x): stats["matched at 68/31"]+=1
            if len(fail)>=3: break
        if len(fail)>=3: complete=False; break
    print("decrement units",n,"complete",complete,dict(stats),"LPs",lp,
          "exact witnesses",nw,"largest q",largestD,
          "elapsed",round(monotonic()-start,1),flush=True)
    if fail: print("fixed-profile failures (not counterexamples):",fail,flush=True)
    if not complete: break
```
