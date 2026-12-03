```python
import sys, tempfile, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="mac15_", dir=".")).resolve()
print("WORK", work, flush=True)
(work / "branch.py").write_text(r'''
from collections import Counter, defaultdict
from functools import cache
from itertools import product, accumulate
from pathlib import Path
import gzip, pickle, time
import numpy as np

ROOT = Path(__file__).resolve().parent
BITS = 128
T = 1 << BITS
N = 15

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((r,)+p for r in range(min(n,cap),0,-1)
                 for p in parts(n-r,r))

P = [parts(n,n) for n in range(N+1)]
@cache
def prefix(p):
    return tuple(accumulate(p))
def dominates(l,m):
    return all(x>=y for x,y in zip(prefix(l),prefix(m))) and len(l)<=len(m)
def target(l,m):
    return len(l)<len(m) and all(x>y for x,y in zip(prefix(l),prefix(m)[:-1]))

@cache
def hooks(l):
    return {(i,j):(v-j-1,sum(u>j for u in l[i+1:]))
            for i,v in enumerate(l) for j in range(v)}

@cache
def edges(l):
    # Return c_l psi_{l/v}/c_v and, independently, monic psi_{l/v}(0,t).
    hl = hooks(l)
    out = defaultdict(list)
    for v0 in product(*(range(w,u+1) for u,w in zip(l,l[1:]+(0,)))):
        v = tuple(x for x in v0 if x)
        r = sum(l)-sum(v)
        if not r:
            continue
        hv = hooks(v)
        C = {j for i,j in hl if (i,j) not in hv}
        w = Counter((a,b+1) for a,b in hl.values())
        w.subtract((a,b+1) for a,b in hv.values())
        h = 1
        for (i,j),(a,b) in hv.items():
            if l[i] != v[i] and j not in C:
                A,B = hl[i,j]
                w[a,b+1] += 1
                w[a+1,b] -= 1
                w[A,B+1] -= 1
                w[A+1,B] += 1
                if a == 0:
                    assert A > 0
                    h *= 1-(T**(b+1))
        out[r].append((v,+w,-w,h))
    return out

@cache
def edgegroup(l,r):
    E = edges(l)[r]
    den = Counter()
    for v,num,d,h in E:
        den |= d
    return (tuple(den.elements()),
            tuple((v,tuple((num+(den-d)).elements())) for v,num,d,h in E))

def trim(x):
    while x and not x[-1]:
        x.pop()
    return x

def mulbin(x,a,b):
    s = b*BITS
    if not a:
        return [v-(v<<s) for v in x]
    y = x+[0]*a
    for j,v in enumerate(x):
        y[j+a] -= v<<s
    return y

def divbin(x,a,b):
    if not a:
        den = 1-(T**b)
        y = []
        for v in x:
            u,rem = divmod(v,den)
            assert rem == 0
            y.append(u)
        return y
    if not x:
        return []
    assert len(x)>a
    s = b*BITS
    end = len(x)-a
    for j in range(a,len(x)):
        x[j] += x[j-a]<<s
    assert not any(x[end:])
    del x[end:]
    return x

@cache
def bias(d):
    return ((1<<(BITS*d))-1)//(T-1) << 62
def unpack(x):
    if not x:
        return np.zeros((1,1), dtype=np.int64)
    d = max(abs(v).bit_length() for v in x)//BITS+2
    z = bias(d)
    raw = b"".join((v+z).to_bytes(16*d,"little") for v in x)
    a = np.frombuffer(raw,dtype="<u8").reshape(len(x),d,2)
    assert not a[:,:,1].any() and a[:,:,0].max() < (1<<63)
    b = a[:,:,0].astype(np.int64)-(1<<62)
    nz = np.flatnonzero(b.any(axis=0))
    return b[:,:int(nz[-1])+1] if len(nz) else b[:1,:1]

def normbound(x):
    return max(abs(int(x.min())),abs(int(x.max())))*x.size

def hall():
    H = {():{():1}}
    hnorm = 1
    for n in range(1,N+1):
        for l in P[n]:
            row = {}
            for m in P[n]:
                if not dominates(l,m):
                    continue
                z = sum(h*H[v].get(m[1:],0) for v,num,d,h in edges(l)[m[0]])
                row[m] = z
                hnorm = max(hnorm,normbound(unpack([z])))
            assert row[l] == 1
            H[l] = row
    # Certify packed Hall recurrence identities: no coefficient of their
    # formal differences can reach the packing radix in absolute value.
    assert hnorm*(1+max(len(E) for l in H for E in edges(l).values())*2**N)<T
    return H,hnorm

def monrow(l,M,H,prevnorm):
    row = {}
    Mnorm = 0
    c0 = 1
    for a,b in hooks(l).values():
        if not a:
            c0 *= 1-T**(b+1)
    for m in P[sum(l)]:
        if not dominates(l,m):
            continue
        D,E = edgegroup(l,m[0])
        x = []
        for v,F in E:
            p = M[v].get(m[1:])
            if p is None:
                continue
            for a,b in F:
                p = mulbin(p,a,b)
            if len(x)<len(p):
                x.extend([0]*(len(p)-len(x)))
            for j,u in enumerate(p):
                x[j] += u
        trim(x)
        for a,b in D:
            x = divbin(x,a,b)
        assert x and x[0] == c0*H[l][m]
        bound = normbound(unpack(x))
        # Verify the formal identity after clearing strip denominators.
        # Evaluation at t=T is injective on differences with height <T.
        assert (bound<<len(D))+sum(prevnorm<<len(F) for v,F in E)<T
        Mnorm = max(Mnorm,bound)
        row[m] = x
    return row,Mnorm

def lower():
    H,hnorm = hall()
    M = {():{():[1]}}
    norm = 1
    for n in range(1,N):
        start = time.monotonic()
        for l in P[n]:
            M[l],s = monrow(l,M,H,norm)
            norm = max(norm,s)
        print("branch", n, sum(len(M[l]) for l in P[n]),
              round(time.monotonic()-start,2), flush=True)
    with gzip.open(ROOT/"lower.pkl.gz","wb",compresslevel=1) as f:
        pickle.dump((H,hnorm,M,norm),f,protocol=5)
    print("lower saved; norm bounds",hnorm,norm,flush=True)

def upper(start=0,stop=None,seconds=235):
    with gzip.open(ROOT/"lower.pkl.gz","rb") as f:
        H,hnorm,M,norm = pickle.load(f)
    deadline = time.monotonic()+seconds
    for i in range(start,len(P[N]) if stop is None else stop):
        path = ROOT/("a%03d.npz"%i)
        if path.exists():
            continue
        l = P[N][i]
        R,mnorm = monrow(l,M,H,norm)
        save = {}
        anorm = 0
        for j,m in enumerate(P[N]):
            if m not in R:
                continue
            p = trim(R[m])
            assert p
            x = unpack(p)
            anorm = max(anorm,normbound(x))
            if target(l,m):
                assert int(x.max())<2**31 and int(x.min())>=-2**31
                save[str(j)] = x.astype(np.int32)
            for v,h in H[m].items():
                if v == m:
                    continue
                y = R[v]
                if len(y)<len(p):
                    y.extend([0]*(len(p)-len(y)))
                for a,u in enumerate(p):
                    y[a] -= h*u
        assert mnorm+len(P[N])*anorm*hnorm<T
        np.savez_compressed(path,**save)
        if i%10==0 or time.monotonic()>deadline or i==len(P[N])-1:
            print("size 15 row",i,l,"targets",len(save),flush=True)
        if time.monotonic()>deadline:
            break
''')
sys.path.insert(0,str(work))
import branch
p = branch.P[15]
print("partitions, dominated, strict targets:",
      len(p), sum(branch.dominates(l,m) for l in p for m in p),
      sum(branch.target(l,m) for l in p for m in p), flush=True)
t0 = time.monotonic()
branch.lower()
remaining = 245-(time.monotonic()-t0)
if remaining>15:
    branch.upper(seconds=remaining-10)
print("saved size-15 rows",len(list(work.glob("a*.npz"))),"of",len(p),flush=True)
```
