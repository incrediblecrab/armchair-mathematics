```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog

start = monotonic()
E = [(4*i+j,4*i+(j+1)%4) for i in range(3) for j in range(4)]
for i in range(2):
    E += [(4*i+j,4*i+4+j) for j in range(4)]
    E += [(4*i+(j+1)%4,4*i+4+j) for j in range(4)]
E += [(9,11)]
base = np.array([1,1,1,1, 11,11,3,3, 11,1,11,3, 3,2,1,5, 9,1,11,7,
                 1,1,11,1, 1,1,1,9, 1])
mutable = tuple(range(4,28))
lo = 2-base%2
B = tuple(map(int,(base-lo)//2))
U = tuple((11-int(lo[i]))//2 if i in mutable else 0 for i in range(29))
def lens(x): return tuple(map(int,lo+2*np.array(x)))

# Enumerate simple odd cycles that can become too short. With at most
# N decrements, a cycle initially longer than 11+2N cannot do so.
N = 3
adj = [[] for _ in range(12)]
for i,(a,b) in enumerate(E):
    adj[a].append((b,i)); adj[b].append((a,i))
raw = {}
def walk(s,u,first,vis,cost,es):
    for v,i in adj[u]:
        d = cost+int(base[i])
        if d>11+2*N: continue
        if v==s and first<u and d%2:
            c = tuple(sorted(j for j in es+(i,) if j in mutable))
            r = (13-d)//2 + sum(B[j] for j in c)
            if r>0: raw[c] = max(raw.get(c,0),r)
        elif v>s and v not in vis:
            walk(s,v,v if first<0 else first,vis|{v},d,es+(i,))
for s in range(12): walk(s,s,-1,{s},0,())
C = []
for c,r in sorted(raw.items(),key=lambda z:len(z[0])):
    if not any(set(h)<=set(c) and t>=r for h,t in C): C.append((c,r))
assert all(sum(B[i] for i in c)>=r for c,r in C)
print("cycle inequalities for this neighborhood:",len(C),flush=True)

def repairs(dec):
    x = list(B)
    for i in dec: x[i]-=1
    allowed = set(mutable)-set(dec)
    needs = [(tuple(i for i in c if i in allowed and x[i]<U[i]),v)
             for c,r in C if (v:=r-sum(x[j] for j in c))>0]
    if any(sum(U[i]-x[i] for i in c)<d for c,d in needs): return set()
    seen,sol = set(),set()
    orig = tuple(x)
    def dfs():
        key = tuple(x)
        if key in seen: return
        seen.add(key)
        violations = []
        tight = set()
        for c,d in needs:
            excess = sum(x[i]-orig[i] for i in c)-d
            if excess<0:
                poss = [i for i in c if x[i]<U[i]]
                if not poss: return
                violations.append(poss)
            elif excess==0:
                tight.update(c)
        if not violations:
            if all(x[i]==orig[i] or i in tight for i in allowed): sol.add(key)
        else:
            for i in min(violations,key=len):
                x[i]+=1; dfs(); x[i]-=1
    dfs()
    return sol

def closure(d):
    for j in range(len(d)): d = np.minimum(d,d[:,j,None]+d[None,j,:])
    return d

def metric(L):
    d = np.full((24,24),9999,dtype=np.int32)
    np.fill_diagonal(d,0)
    for (a,b),t in zip(E,L):
        for p in (0,1):
            u,v = a+12*p,b+12*(p^(t%2))
            d[u,v]=d[v,u]=t
    d = closure(d)
    f = [0,1,2,3,12,13,14,15]
    return int(np.diag(d[:12,12:]).min()),tuple(map(int,d[np.ix_(f,f)].flat))
@lru_cache(None)
def cross(s,t):
    a,b = np.array(s).reshape(8,8),np.array(t).reshape(8,8)
    rot = [3,0,1,2,7,4,5,6]
    d = closure(np.minimum(a,b[np.ix_(rot,rot)]))
    return int(np.diag(d[:4,4:]).min())

V = (np.arange(4096)[None,:]>>np.arange(12)[:,None])&1
Z = np.array([V[a]*V[b] for a,b in E])
S = np.array([V[0]*V[2],V[1]*V[3]])
corners = [(0,0),(1,0),(0,1)]
certs = [[] for p in corners]
numlp = 0
miss = Counter()
firstmiss = {}
def corner(L,k):
    global numlp
    if any(all(a<=b for a,b in zip(req,L)) for req in certs[k]): return True
    p = corners[k]
    numlp += 1
    ell = np.array(L)
    ids = np.flatnonzero(~Z[ell==1].any(axis=0))
    M = np.vstack((np.ones(len(ids),int),V[:,ids],S[:,ids]))
    rhs = [11]+[5]*12+[5-p[0],5-p[1]]
    active = np.flatnonzero((ell>1)&(ell<10+ell%2))
    H = Z[active][:,ids]*(2*(ell[active]%2)-1)[:,None]
    h = ell[active]//2-5*(1-ell[active]%2)
    # Favor low required lengths on paths that could still be shortened.
    obj = (Z[:,ids]*(2*(ell%2)-1)[:,None]*(ell>1)[:,None]).sum(axis=0)
    ans = linprog(obj,A_eq=M,b_eq=rhs,A_ub=H,b_ub=h,bounds=(0,None),method="highs-ds")
    if not ans.success:
        assert ans.status==2,ans.message
        return False  # unresolved, not asserted infeasible without exact dual
    nz = np.flatnonzero(ans.x>0)
    fr = [Fraction(float(t)).limit_denominator(1000000) for t in ans.x[nz]]
    D = lcm(*(t.denominator for t in fr))
    w = np.array([int(t*D) for t in fr],dtype=object)
    assert min(w)>=0 and list(M[:,nz]@w)==[t*D for t in rhs]
    ov = Z[:,ids[nz]]@w
    ceil = lambda a:(int(a)+D-1)//D
    req = tuple(1+2*ceil(z) if t%2 else max(2,2*ceil(5*D-z)) for t,z in zip(L,ov))
    assert all(a<=b for a,b in zip(req,L))
    certs[k] = [old for old in certs[k] if not all(a<=b for a,b in zip(req,old))]
    certs[k].append(req)
    return True

classes = Counter()
for n in range(N+1):
    count = Counter()
    for dec in combinations_with_replacement([i for i in mutable if B[i]],n):
        if any(dec.count(i)>B[i] for i in set(dec)): continue
        count["decrement multisets"]+=1
        sol = repairs(dec)
        if not sol: count["unrepairable"]+=1
        for x in sorted(sol):
            L = lens(x)
            g,s = metric(L)
            assert g>=13,(L,g)
            mask = sum(1<<j for j in range(3) if corner(L,j))
            if mask!=7:
                miss[n,mask]+=1
                firstmiss.setdefault((n,mask),L)
            count["minimal caps"]+=1
            count["full triangle"]+=int(mask==7)
            classes[g,s,mask]+=1
    print("decrement units",n,dict(count),"cumulative LPs",numlp,
          "undominated witnesses",list(map(len,certs)),
          "elapsed",round(monotonic()-start,1),flush=True)
    bypair = Counter()
    for (g,s,a),m in classes.items():
        for (h,t,b),z in classes.items():
            rotated = (b&1)|((b&2)<<1)|((b&4)>>1)
            bypair[min(g,h,cross(s,t)),bool(a&rotated)] += m*z
    print("cumulative ordered pairs (exact odd girth, common certified corner):",
          sorted(bypair.items()),"unresolved corners",dict(miss),flush=True)
    if firstmiss: print("first unresolved examples",firstmiss,flush=True)
    if monotonic()-start>160: break
```
