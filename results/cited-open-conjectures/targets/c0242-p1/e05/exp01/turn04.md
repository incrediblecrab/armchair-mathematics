```python
from collections import Counter
from functools import lru_cache
from math import comb, isqrt
from time import monotonic
from pysat.solvers import Glucose4

deadline = monotonic() + 260
sizes = [
    9591,9593,9595,9597,12897,14147,14157,15719,15721,15723,15725,
    15863,15865,16177,16179,16181,19167,19169,19171,19173,19369,19371,
    19377,19645,19647,19649,19651,19653,19655,19657,19659,19665,20845,
    20847,20853,22233,22609,22611,22617,22857,22865,22867,22869,24321,
    25297,25299,25507,25509,25511,25513,25515,25517,25519,25521,25775,
    25777,28265,28267,28269,28271
]
L = 32767
isp = bytearray(b"\1")*(L+1)
isp[:2] = b"\0\0"
for p in range(2,isqrt(L)+1):
    if isp[p]:
        isp[p*p::p] = bytes((L-p*p)//p+1)
primes = [p for p in range(2,L+1) if isp[p]]

# x_k=1 iff sigma_k=-1. For each t=0..3 the degree hypothesis forces
# sum_j C(n-t,j)*sigma_(h+j)=0, h=0..t. Reflection identifies h with t-h.
# In the centered odd rows keep just the lower half, BEFORE modular reduction.
def sparse_row(m,p,limit):
    digits = []
    step, count = 1,1
    while m:
        d = m % p
        count *= d+1
        if count>limit:
            return None
        if d:
            digits.append((step,d))
        step *= p
        m //= p
    row = [(0,1)]
    for step,d in digits:
        row = [(j+i*step, w*(comb(d,i)%p)%p)
               for i in range(d+1) for j,w in row]
    return row

def constraints(n,K):
    rows = []
    seen = set()
    for t in range(4):
        m = n-t
        for p in primes:
            if p>n+1:
                break
            terms = sparse_row(m,p,2*K+4)
            if terms is None:
                continue
            for h in range(t//2+1):
                half = 2*h==t
                coef = Counter()
                for j,a in terms:
                    if half and 2*j>m:
                        continue
                    k = min(j+h,n-j-h)
                    if k:  # x_0=0, fixing complement
                        coef[k] += a
                w = tuple(sorted((k,a%p) for k,a in coef.items() if a%p))
                if len(w)>K:
                    continue
                target = pow(2,m-1-int(half),p)
                key = (p,w,target)
                if key not in seen:
                    seen.add(key)
                    rows.append((len(w),p,t,h,w,target))
    rows.sort(key=lambda z:z[:4])
    return rows

class TooBig(Exception):
    pass

def encode(w,target,p,first_id,node_limit):
    # Ordered decision diagram for the exact modular subset sum. Suffix
    # bitsets prune impossible residues. No clauses survive an aborted row.
    w = sorted(w,key=lambda kv:(-min(kv[1],p-kv[1]),kv[1],kv[0]))
    mask = (1<<p)-1
    suf = [0]*(len(w)+1)
    suf[-1] = 1
    for i in reversed(range(len(w))):
        a,b = w[i][1],suf[i+1]
        suf[i] = b | (((b<<a) | (b>>(p-a))) & mask)
    # First two ids are not variables: use 0/None for false/true terminals.
    clauses = []
    nodes = {}
    visited = 0
    @lru_cache(None)
    def rec(i,r):
        nonlocal visited
        if not ((suf[i]>>r)&1):
            return 0
        if i==len(w):
            return None
        visited += 1
        if visited>4*node_limit:
            raise TooBig
        k,a = w[i]
        l = rec(i+1,r)
        h = rec(i+1,(r-a)%p)
        if l==h:
            return l
        key = (k,l,h)
        if key in nodes:
            return nodes[key]
        if len(nodes)>=node_limit:
            raise TooBig
        z = first_id+len(nodes)
        nodes[key] = z
        # Only z => selected child is necessary; root is later assumed true.
        for lit,child in ((k+1,l),(-(k+1),h)):
            if child is not None:
                clauses.append([-z,lit]+([child] if child else []))
        return z
    root = rec(0,target)
    return root,clauses,len(nodes)

def search(n):
    rows = constraints(n,42)
    next_id = n//2+3
    labels = {}
    assumptions = []
    skipped = 0
    with Glucose4() as sat:
        def trial():
            if monotonic()>deadline:
                return None
            sat.conf_budget(18000)
            res = sat.solve_limited(assumptions=assumptions)
            if res is False:
                core = sat.get_core()
                assert core and sat.solve(assumptions=core) is False
                return [labels[i] for i in core]
            return None
        for length,p,t,h,w,target in rows:
            if monotonic()>deadline:
                return None,len(assumptions),skipped
            try:
                root,clauses,count = encode(w,target,p,next_id,
                                            3000 if length<=30 else 5500)
            except TooBig:
                skipped += 1
                continue
            if root is None:
                continue
            if root==0:
                return [(t,h,p)],len(assumptions)+1,skipped
            next_id += count
            for c in clauses:
                sat.add_clause(c)
            labels[root] = (t,h,p)
            assumptions.append(root)
            if len(assumptions)%7==0:
                core = trial()
                if core:
                    return core,len(assumptions),skipped
            if next_id>n//2+180000:
                break
        return trial(),len(assumptions),skipped

# Independent exact check of the integer equations and of every coefficient
# of the sparse, folded rows on small odd grids.
for n in (15,35,63,105):
    for length,p,t,h,w,target in constraints(n,42):
        m = n-t
        half = 2*h==t
        d = Counter()
        for j in range((m//2 if half else m)+1):
            k = min(h+j,n-h-j)
            d[k] += comb(m,j)
        assert tuple(sorted((k,v%p) for k,v in d.items() if k and v%p))==w
        assert sum(d.values())//2 % p==target
    for mask in range(16):
        s = n//2
        sig = [1-2*((mask>>((i*i+i//3)%4))&1) for i in range(s+1)]
        sig += sig[::-1]
        F = [(1+(-1)**k*v)//2 for k,v in enumerate(sig)]
        for t in range(4):
            m = n-t
            for h in range(t//2+1):
                a = sum(comb(m,j)*sig[h+j] for j in range(m+1))
                b = sum((-1)**j*comb(m,j)*F[h+j] for j in range(m+1))
                assert a==2*(-1)**h*b

done,remain,examples = [],[],{}
for n in sizes:
    if monotonic()>deadline:
        break
    core,nrows,skipped = search(n)
    if core:
        done.append(n)
        if len(examples)<8 or len(core)==1:
            examples[n]=core
    else:
        remain.append(n)
    print(n,"UNSAT" if core else "unfinished","core size",
          len(core) if core else None,"rows",nrows,"large rows skipped",skipped,
          flush=True)
print("new exclusions relative to turn 3:",done)
print("not excluded here:",remain,"not attempted:",sizes[len(done)+len(remain):])
print("reproducible modular cores (t,h,p; centered rows halved):",examples)
```
