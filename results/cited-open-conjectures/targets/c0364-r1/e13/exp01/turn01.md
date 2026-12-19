```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="conjribbon_", dir="."))
print("workspace", work, flush=True)
src = r'''
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import accumulate
from math import lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, eye, hstack
from sympy import Matrix

def compositions(s, k):
    if k == 1:
        yield (s,)
    else:
        for i in range(s + 1):
            for rest in compositions(s-i, k-1):
                yield (i,) + rest

def ribbon(rows):
    l, n = [], []
    start = 0
    for x in reversed(rows):
        l.append(start)
        n.append(start+x)
        start += x-1
    return tuple(reversed(l)), tuple(reversed(n))

def tr(p):
    return tuple(sum(x >= j for x in p) for j in range(1, max(p, default=0)+1))

@lru_cache(None)
def add(p):
    return tuple((i, p[:i]+(x+1,)+p[i+1:]) for i,x in enumerate(p+(0,))
                 if i == 0 or p[i-1] > x)

@lru_cache(None)
def steps(p, last, down):
    return tuple((q,i) for i,q in add(p) if (i > last) == down)

def ribbon_dp(rows, words=False):
    # A ballot prefix is a partition p. The next letter is larger than
    # the previous one exactly at a row break (one-column overlap).
    cuts = set(accumulate(rows))
    states = {((1,),0): (1,) if words else 1}
    for t in range(1, sum(rows)):
        new = {}
        for (p,last), val in states.items():
            for q,i in steps(p,last,t in cuts):
                key = q,i
                if words:
                    old = new.get(key, ())
                    if old is None:
                        continue
                    new[key] = (None if val is None or len(old)+len(val)>3 else
                                old + tuple((w << 5) | (i+1) for w in val))
                else:
                    new[key] = min(4, new.get(key,0)+val)
        states = new
    out = {}
    for (p,last),val in states.items():
        if words:
            old = out.get(p, ())
            out[p] = None if old is None or val is None or len(old)+len(val)>3 else old+val
        else:
            out[p] = min(4, out.get(p,0)+val)
    return {p:v for p,v in out.items() if (v is not None and len(v)==3 if words else v==3)}

def catalog(rows):
    l,n = ribbon(rows)
    L,N = tr(l),tr(n)
    return sorted({(L,tr(m),N) for m in ribbon_dp(rows)})

@lru_cache(None)
def hive_system(n):
    def ix(i,j):
        return j*(j+1)//2+i
    rr = []
    for j in range(2,n+1):
        for i in range(1,j):
            rr.extend((
                (ix(i,j),ix(i-1,j-1),ix(i-1,j),ix(i,j-1)),
                (ix(i-1,j-1),ix(i,j-1),ix(i-1,j-2),ix(i,j)),
                (ix(i,j-1),ix(i,j),ix(i-1,j-1),ix(i+1,j)),
            ))
    internal = [ix(i,j) for j in range(2,n) for i in range(1,j)]
    Q = np.zeros((len(rr),ix(n,n)+1),dtype=np.int64)
    for k,(a,b,c,d) in enumerate(rr):
        for x,s in ((a,1),(b,1),(c,-1),(d,-1)):
            Q[k,x] += s
    return Q, internal, np.ascontiguousarray(Q[:,internal])

def hive(B, word):
    l,m,nu = B
    n = len(nu)
    l = l+(0,)*(n-len(l))
    digits = []
    while word:
        digits.append(word & 31)
        word >>= 5
    digits.reverse()
    assert len(digits)==sum(m)
    used = [0]*(n+1)
    H, pos, lam = [0], 0, 0
    for j in range(1,n+1):
        length = nu[j-1]-l[j-1]
        for x in digits[pos:pos+length]:
            assert 1 <= x <= j
            used[x] += 1
        pos += length
        lam += l[j-1]
        H.extend(lam+x for x in accumulate(used[:j+1]))
    assert tuple(used[1:]) == m+(0,)*(n-len(m))
    Q,_,_ = hive_system(n)
    H = np.array(H,dtype=np.int64)
    assert min(Q@H)>=0
    return H

def integral_direction(x):
    fs = [Fraction(float(t)).limit_denominator(100000) for t in x]
    d = lcm(*(f.denominator for f in fs))
    return np.array([int(f*d) for f in fs],dtype=object)

@lru_cache(maxsize=4096)
def opening(n, tight_bytes):
    Q,internal,R = hive_system(n)
    tight = np.frombuffer(tight_bytes,dtype=np.bool_)
    A = R[tight]
    k,p = A.shape
    lp = linprog(np.r_[np.zeros(p),-np.ones(k)],
                 A_ub=hstack((-csr_matrix(A),eye(k)),format="csr"), b_ub=np.zeros(k),
                 bounds=[(None,None)]*p+[(0,1)]*k, method="highs-ds")
    assert lp.success, lp.message
    v = integral_direction(lp.x[:p])
    y = integral_direction(-lp.ineqlin.marginals)
    s = A@v
    # Together these are an exact primal/dual optimality certificate:
    # v opens every indicated slack by >=1, while y forces the rest shut.
    assert min(s)>=0 and min(y)>=0 and not any(A.T@y)
    assert np.array_equal(s==0,y>0)
    forced = tight.copy()
    forced[tight] = (s==0)
    E = Matrix(R[forced].tolist()) if forced.any() else Matrix.zeros(0,p)
    d = p-E.to_DM().rank()
    return int(d),forced,v

def double_count(B):
    l,m,nu = B
    l = l+(0,)*(len(nu)-len(l))
    lengths = tuple(2*(y-x) for x,y in zip(l,nu))
    target = tuple(2*y for y in m)
    @lru_cache(None)
    def f(r,c,p,above,tail):
        if r==len(lengths):
            return int(p==target)
        if c==lengths[r]:
            return f(r+1,0,p,tail,())
        total=0
        for i,q in add(p):
            if i>=len(target) or q[i]>target[i]:
                continue
            if (c and i>tail[-1]) or (r and c<2 and i<=above[c]):
                continue
            total+=f(r,c+1,q,above,(tail+(i,))[-2:])
        return total
    return f(0,0,(),(),())

def classify(B, ws):
    n = len(B[2])
    Q,internal,R = hive_system(n)
    H = [hive(B,w) for w in ws]
    assert len({tuple(h) for h in H})==3
    sl = np.array([Q@h for h in H])
    d,forced,v = opening(n,(sl[0]==0).tobytes())
    assert np.all(sl[:,forced]==0)
    interior = int(np.sum(np.all(sl[:,~forced]>0,axis=1)))
    if d>=3:
        # Move to relative interior, then perturb in three exact null directions.
        D = R@v
        t = 1+max(abs(x) for x in D)
        h = H[0].astype(object)*t
        h[internal] += v
        assert min(Q@h)>=0 and min((Q@h)[~forced])>0
        E = Matrix(R[forced].tolist()) if forced.any() else Matrix.zeros(0,len(v))
        basis = E.nullspace()[:3]
        dirs = []
        for b in basis:
            u = np.array([int(x*lcm(*(int(y.q) for y in b))) for x in b],dtype=object)
            delta=np.zeros(len(h),dtype=object)
            delta[internal]=u
            dirs.append(delta)
        k=1+max(abs(x) for delta in dirs for x in Q@delta)
        points = [h*k]+[h*k+delta for delta in dirs]
        assert all(min(Q@z)>=0 for z in points)
        print("HIT dimension",d,"triple",B,"three base words",ws,
              "four full hives in order (j=0..n,i=0..j), common denominator",t*k,
              "numerators",[z.tolist() for z in points],flush=True)
    if d==2 and interior:
        print("HIT planar",B,"interior count",interior,"three base words",ws,
              "double count",double_count(B),flush=True)
    return d,interior
'''
(work/"engine.py").write_text(src)
import sys, time, pickle
sys.path.insert(0,str(work.resolve()))
from engine import *
started=time.monotonic()
records={}
for area in range(18,22):
    groups={}
    for extra in compositions(area-18,9):
        rows=tuple(x+2 for x in extra)
        triples=catalog(rows)
        if triples:
            groups[rows]=triples
    records[area]=groups
    print("original rank 9, all row lengths >=2; conjugate rank, area, ribbon shapes with base-three, triples:",
          area-8,area,len(groups),sum(map(len,groups.values())),flush=True)
(work/"catalog.pkl").write_bytes(pickle.dumps(records))

result={}
for area,groups in records.items():
    hist=Counter()
    for rows,triples in groups.items():
        L,_,N=triples[0]
        padded=L+(0,)*(len(N)-len(L))
        rows_t=tuple(y-x for x,y in zip(padded,N))
        target=ribbon_dp(rows_t,True)
        assert set(target)=={B[1] for B in triples}
        for B in triples:
            result[B]=key=classify(B,target[B[1]])
            hist[key]+=1
            if key[0]>=3 or (key[0]==2 and key[1]):
                (work/"hit.pkl").write_bytes(pickle.dumps((B,target[B[1]])))
                raise SystemExit
        if time.monotonic()-started>205:
            break
    print("certified (dimension,relative-interior integer count):",area,sorted(hist.items()),
          "elapsed",round(time.monotonic()-started,1),flush=True)
    if time.monotonic()-started>205:
        break
(work/"results.pkl").write_bytes(pickle.dumps(result))
print("certified total",len(result),"LP cache",opening.cache_info(),flush=True)
```
