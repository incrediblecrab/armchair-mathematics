```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import isqrt
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()
N = 33000
phi = list(range(N))
pr = [[] for _ in range(N)]
for p in range(2, N):
    if phi[p] == p:
        for j in range(p, N, p):
            phi[j] -= phi[j] // p
            pr[j].append(p)
fib = defaultdict(list)
for j in range(2, N):
    if phi[j] > 128 and 2*phi[j] < 194*(1 << len(pr[j])):
        fib[phi[j]].append(j)
pairs = [(d,n,m) for d,js in sorted(fib.items()) for n,m in combinations(js,2)]
ids = sorted({j for d,n,m in pairs for j in (n,m)})

def lowhalf(j):
    k = phi[j]//2
    a = [1]+[0]*k
    ds = [(j,1)]
    for p in pr[j]:
        ds += [(d//p,-s) for d,s in ds]
    for d,s in ds:
        if s == 1:
            for i in range(k,d-1,-1): a[i] -= a[i-d]
        else:
            for i in range(d,k+1): a[i] += a[i-d]
    return a
lo = {j:lowhalf(j) for j in ids}
at = {j:(2*sum(a[:-1])+a[-1],
         2*(sum(a[:-1:2])-sum(a[1:-1:2]))+(-1)**(len(a)-1)*a[-1])
      for j,a in lo.items()}

# Keep the SAME exact constant and endpoint choices across primes.
tasks = {}
for d,n,m in pairs:
    A,B = (at[n][i]+at[m][i] for i in (0,1))
    choices = {(c,u,v) for u in range(1,isqrt(A)+1) if A%(u*u)==0
               for v in range(1,isqrt(B)+1) if B%(v*v)==0 and (u-v)%2==0
               for c in (1,2) if c==1 or all(2*d<=88*(1<<len(pr[j])) for j in (n,m))}
    assert choices
    tasks[d,n,m] = choices
print("D>128 input:",len(tasks),"pairs;",sum(map(len,tasks.values())),
      "exact (pair,constant,endpoints) scenarios",flush=True)

C = np.zeros((9,9),dtype=np.int32)
C[0,0],C[1,1] = 2,1
for i in range(2,9):
    C[i,1:] = C[i-1,:-1]
    C[i] -= C[i-2]
# Constant correlation multiplies 1, not L_0=2.
C[0,0] = 1

def octic_norms(p,c,u,v):
    # Every monic f over F_p having f(0)=c,f(1)=u,f(-1)=v.
    a = np.zeros((p**5,9),dtype=np.int32)
    a[:,0],a[:,8] = c,1
    s = np.arange(len(a))
    for k in range(1,6):
        a[:,k] = s%p
        s //= p
    a[:,6] = ((u+v)*pow(2,-1,p)-c-1-a[:,2]-a[:,4])%p
    a[:,7] = ((u-v)*pow(2,-1,p)-a[:,1]-a[:,3]-a[:,5])%p
    assert np.all(a.sum(axis=1)%p==u)
    assert np.all((a[:,::2].sum(axis=1)-a[:,1::2].sum(axis=1))%p==v)
    corr = np.stack([(a[:,:9-i]*a[:,i:]).sum(axis=1)%p for i in range(9)],axis=1)
    g = (corr @ C)*pow(c,-1,p)%p
    assert np.all(g[:,8]==1)
    return np.unique(g[:,:8],axis=0).astype(np.int16)

def resultant(A,B,p):
    A,B = list(map(int,A)),list(map(int,B))
    def trim(V):
        while V and not V[-1]: V.pop()
    trim(A); trim(B)
    z = 1
    while len(B)>1:
        m,n = len(A)-1,len(B)-1
        b = B[-1]
        inv = pow(b,-1,p)
        R = A[:]
        while len(R)>=len(B):
            k = len(R)-len(B)
            q = R[-1]*inv%p
            for i in range(n+1): R[k+i] = (R[k+i]-q*B[i])%p
            trim(R)
        if not R: return 0
        z = z*(-1 if m*n%2 else 1)*pow(b,m-len(R)+1,p)%p
        A,B = B,R
    return z*pow(B[0],len(A)-1,p)%p if B else 0

def group_pass(p,c,u,v,records):
    gs = octic_norms(p,c,u,v)
    js = sorted({j for d,n,m in records for j in (n,m)})
    K = max(phi[j]//2 for j in js)
    # Exact carry-free packing of nonnegative 16-bit lanes. Each lane
    # stores one coefficient of one remainder, before reduction mod p.
    assert (K+1)*(p-1)**2 < 65536
    div_ok, unit_ok = set(),set()
    for pos in range(0,len(gs),1800):
        g = gs[pos:pos+1800]
        shape = g.shape
        def pack(z): return int.from_bytes(z.astype("<u2").tobytes(),"little")
        one = np.zeros(shape,dtype=np.int16)
        one[:,0] = 1
        prev,cur = 2*one,np.zeros_like(one)
        cur[:,1] = 1
        L = [pack(one),pack(cur)]
        for k in range(2,K+1):
            q = -cur[:,7,None]*g-prev
            q[:,1:] += cur[:,:7]
            prev,cur = cur,q%p
            L.append(pack(cur))
        rem = {}
        for j in js:
            a = lo[j]
            # a[k] + sum_{h>=1} a[k-h] L_h(t)
            q = sum((z%p)*L[h] for h,z in enumerate(reversed(a)) if z%p)
            rem[j] = (np.frombuffer(q.to_bytes(2*g.size,"little"),dtype="<u2")
                      .reshape(shape)%p).astype(np.uint8)
        for key in records:
            if key in unit_ok: continue
            d,n,m = key
            hits = np.flatnonzero(np.all((rem[n]+rem[m])%p==0,axis=1))
            if len(hits): div_ok.add(key)
            for i in hits:
                # For monic f of constant c, with monic normalized
                # trace norm g, Res(f,Phi_n)=c^(D/2) Res(g,Psi_n).
                # Here Phi_n=x^(D/2) Psi_n(x+1/x). Real conjugate
                # pairs make the integer resultant positive; above
                # D=128 the listed nonunit exceptions are impossible.
                r = resultant([*g[i],1],rem[n][i],p)
                if pow(c,d//2,p)*r%p==1:
                    unit_ok.add(key)
                    break
    return div_ok,unit_ok

for p in (3,5):
    grouped = defaultdict(dict)
    for key,opts in tasks.items():
        for c,u,v in opts:
            grouped[c,u%p,v%p].setdefault(key,set()).add((c,u,v))
    divpairs = set()
    new = defaultdict(set)
    for (c,u,v),records in sorted(grouped.items()):
        div_ok,unit_ok = group_pass(p,c,u,v,records)
        divpairs.update(div_ok)
        for key in unit_ok: new[key].update(records[key])
    print("prime",p,"input pairs",len(tasks),"norm-divisibility survivors",len(divpairs),
          "also positive unit resultant",len(new),
          "surviving exact scenarios",sum(map(len,new.values())),
          "seconds",round(monotonic()-start,2),flush=True)
    tasks = new

print("remaining counts by totient:",sorted(Counter(d for d,n,m in tasks).items()),flush=True)
print("remaining pairs (indices only):", sorted((n,m) for d,n,m in tasks),flush=True)
```
