```python
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
from hashlib import sha256
from shutil import disk_usage
import sys
import numpy as np

start = monotonic()
work = Path(mkdtemp(prefix="ps32-", dir="."))
lib = work / "centroid32.py"
lib.write_text(r'''
from collections import Counter
from functools import cache, lru_cache
from math import comb, prod
import numpy as np

P = 998244353
U = np.uint64
W = [[0] + [pow((1-pow(q,j,P)) % P, -1, P) for j in range(1,33)]
     for q in (3,9)]

def parts(n, least=1):
    if n == 0:
        yield ()
    for k in range(least, min(15,n)+1):
        for tail in parts(n-k,k):
            yield (k,) + tail

forest = [1] + [0]*31
R = [0]
for k in range(1,17):
    R.append(forest[k-1])
    if k < 16:
        forest = [sum(comb(R[k]+j-1,j)*forest[t-j*k]
                      for j in range(t//k+1)) for t in range(32)]

@cache
def count(part):
    return prod(comb(R[k]+m-1,m) for k,m in Counter(part).items())

profiles = list(parts(31))
plans = []
for pr in profiles:
    cuts = [(pr[:i],pr[i:]) for i in range(1,len(pr))]
    a,b = min(cuts,key=lambda ab: (max(map(count,ab)),
                                    count(ab[0])*count(ab[1]),
                                    abs(sum(ab[0])-sum(ab[1]))))
    plans.append((a,b))
assert sum(map(count,profiles)) == forest[31] == 82270184950
assert comb(R[16]+1,2) == 27702225271

code = [None,np.array([2],dtype=U)]
last = [None,np.array([0],dtype=np.int8)]
idx = [None,np.array([0],dtype=np.int32)]
F = [[None,np.ones((1,1),dtype=np.uint32)] for w in W]
S = [[None,np.array([w[1]],dtype=np.uint32)] for w in W]

def make_roots():
    for n in range(2,17):
        code.append(np.empty(R[n],dtype=U))
        last.append(np.empty(R[n],dtype=np.int8))
        idx.append(np.empty(R[n],dtype=np.int32))
        for f in F:
            f.append(np.empty((R[n],n),dtype=np.uint32))
        pos = 0
        for k in range(1,n):
            t = n-k
            eligible = np.flatnonzero(last[t]<=k)
            lo = np.where(last[t][eligible]==k,idx[t][eligible],0)
            counts = R[k]-lo.astype(np.int64)
            m = int(counts.sum())
            if not m:
                continue
            tt = np.repeat(eligible,counts)
            cc = np.arange(m)-np.repeat(np.cumsum(counts)-counts-lo,counts)
            for off in range(0,m,4096):
                ti,ci = tt[off:off+4096],cc[off:off+4096]
                sl = slice(pos,pos+len(ci))
                code[n][sl] = (((code[t][ti]>>1)<<(2*k))|code[k][ci])<<1
                last[n][sl],idx[n][sl] = k,ci
                for f,s in zip(F,S):
                    x = f[t][ti].astype(U)
                    h = np.column_stack((s[k][ci],P-f[k][ci])).astype(U)
                    y = np.zeros((len(ci),n),dtype=U)
                    for i in range(t):
                        y[:,i:i+k+1] += x[:,i,None]*h
                    f[n][sl] = y % P
                pos += len(ci)
        assert pos == R[n] and np.unique(code[n]).size == pos
        for f,s,w in zip(F,S,W):
            s.append((f[n].astype(U) @ np.asarray(w[1:n+1],dtype=U)
                      % P).astype(np.uint32))
make_roots()

@cache
def choose_table(k,j):
    return np.array([comb(i,j) for i in range(R[k]+j-1)],dtype=np.int64)

def decode(part,ranks):
    ranks = np.array(ranks,dtype=np.int64,copy=True)
    ids = []
    for k,m in Counter(part).items():
        radix = comb(R[k]+m-1,m)
        r = ranks % radix
        ranks //= radix
        if R[k] == 1:
            ids.extend([np.zeros_like(r)]*m)
        elif m == 1:
            ids.append(r)
        else:
            group = []
            for j in range(m,0,-1):
                table = choose_table(k,j)
                v = np.searchsorted(table,r,side="right")-1
                group.append(v-(j-1))
                r = r-table[v]
            ids.extend(reversed(group))
    assert not np.any(ranks)
    return ids

@lru_cache(maxsize=12)
def side(part,lo,hi):
    ranks = np.arange(lo,hi,dtype=np.int64)
    if part == (16,):
        return ranks,ranks,tuple(f[16][lo:hi].astype(U) for f in F)
    ids = decode(part,ranks)
    leaves = part.count(1)
    polys = []
    for f,s,w in zip(F,S,W):
        leafpower = np.array([(-1)**i*comb(leaves,i)*pow(w[1],leaves-i,P)%P
                              for i in range(leaves+1)],dtype=U)
        x = np.broadcast_to(leafpower,(hi-lo,leaves+1))
        for k,j in zip(part[leaves:],ids[leaves:]):
            h = np.column_stack((s[k][j],P-f[k][j])).astype(U)
            y = np.zeros((hi-lo,x.shape[1]+k),dtype=U)
            for i in range(k+1):
                y[:,i:i+x.shape[1]] += h[:,i,None]*x
            x = y % P
        polys.append(x)
    return ids[0],ids[-1],tuple(polys)

@cache
def kernels(bic,a,b):
    if bic:
        return tuple(np.array([[(w[i]*w[j]-w[i+j])%P for j in range(1,b+1)]
                               for i in range(1,a+1)],dtype=U) for w in W)
    return tuple(np.array([w[1+i:2+i+b] for i in range(a+1)],dtype=U)
                 for w in W)

def dot(x,y):
    # At most 16 products per accumulator: no uint64 wraparound.
    if x.shape[1] <= 16:
        return (x @ y) % P
    out = None
    for i in range(0,x.shape[1],16):
        z = (x[:,i:i+16] @ y[i:i+16]) % P
        out = z if out is None else out+z
    return out % P

def shape(pid):
    return ((R[16],R[16]) if pid==-1 else tuple(map(count,plans[pid])))

def blocks(pid,lo=0,hi=None):
    a,b = ((16,),(16,)) if pid==-1 else plans[pid]
    na,nb = shape(pid)
    if hi is None:
        hi = na
    assert 0 <= lo <= hi <= na
    K = kernels(pid==-1,sum(a),sum(b))
    for i0 in range(lo,hi,256):
        i1 = min(i0+256,hi)
        _,last_a,A = side(a,i0,i1)
        G = [dot(x,k).T.copy() for x,k in zip(A,K)]
        for j0 in range(i0 if pid==-1 else 0,nb,4096):
            j1 = min(j0+4096,nb)
            first_b,_,B = side(b,j0,j1)
            valid = ((first_b[:,None]>=last_a[None,:]) if a[-1]==b[0]
                     else None)
            v0,v1 = (dot(x,g) for x,g in zip(B,G))
            yield i0,j0,valid,(v0<<32)|v1

def encoding(pid,i,j):
    if pid==-1:
        return "B",tuple(sorted((int(code[16][i]),int(code[16][j]))))
    a,b = plans[pid]
    ids = decode(a,[i])+decode(b,[j])
    return "U",tuple(int(code[k][v[0]]) for k,v in zip(a+b,ids))
''', encoding="ascii")
sys.path.insert(0,str(work.resolve()))
import centroid32 as c

print("reusable generator:", str(lib), "SHA256:", sha256(lib.read_bytes()).hexdigest())
print("profiles:",len(c.profiles),"largest side table in any plan:",
      max(max(c.shape(i)) for i in range(len(c.profiles))))
print("denominator pair:",tuple(c.prod(1-pow(q,j,c.P) for j in range(1,33))%c.P
                                 for q in (3,9)))
print("packed-key bytes for full census:",8*(82270184950+27702225271),
      "free workspace bytes:",disk_usage(work).free,flush=True)

# Pool entire small profiles (not isolated tests per profile) with a slab of
# the central-edge class. Keep sorted keys in RAM; no large scratch file.
ordered = sorted(range(len(c.profiles)),key=lambda i:(c.count(c.profiles[i]),i))
spec = []
uc = 0
for pid in ordered:
    m = c.count(c.profiles[pid])
    if uc+m > 12000000:
        break
    spec.append((pid,0,c.shape(pid)[0],m))
    uc += m
rows = 80
bc = rows*c.R[16]-c.comb(rows,2)
spec.append((-1,0,rows,bc))
keys = np.empty(uc+bc,dtype=np.uint64)
pos = 0
for pid,lo,hi,expected in spec:
    begin = pos
    for i,j,valid,x in c.blocks(pid,lo,hi):
        vals = x.ravel() if valid is None else x[valid]
        keys[pos:pos+len(vals)] = vals
        pos += len(vals)
    assert pos-begin == expected,(pid,pos-begin,expected)
assert pos == keys.size
keys.sort()

def tied(both):
    adjacent = []
    for i in range(0,pos-1,1<<19):
        j = min(pos-1,i+(1<<19))
        d = keys[i:j]^keys[i+1:j+1]
        hits = np.flatnonzero(d==0 if both else d<(1<<32))
        if hits.size:
            adjacent.append(i+hits)
    if not adjacent:
        return 0,np.empty(0,dtype=np.int64)
    a = np.concatenate(adjacent)
    runs = np.diff(np.r_[0,np.flatnonzero(np.diff(a)!=1)+1,len(a)])
    return int((runs*(runs+1)//2).sum()),a

n1,_ = tied(False)
n2,idx2 = tied(True)
print("complete U profiles:",len(spec)-1,"last included:",c.profiles[spec[-2][0]],
      "U:",uc,"B:",bc,"pooled:",pos)
print("q=3 tied pairs:",n1,"both-point tied pairs:",n2)
print("SHA256 sorted little-endian uint64 keys:",
      sha256(keys.astype("<u8",copy=False)).hexdigest(),flush=True)
wanted = np.unique(keys[idx2])
del keys
if wanted.size:
    for pid,lo,hi,_ in spec:
        for i,j,valid,x in c.blocks(pid,lo,hi):
            hit = np.isin(x,wanted)
            if valid is not None:
                hit &= valid
            for y,z in zip(*np.nonzero(hit)):
                v = int(x[y,z])
                print("RETAIN", (v>>32,v&0xffffffff),
                      c.encoding(pid,i+int(z),j+int(y)))
print("elapsed seconds:",round(monotonic()-start,2))
```
