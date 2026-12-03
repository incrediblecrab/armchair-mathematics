```python
from collections import Counter
from functools import cache
from hashlib import sha256
from math import comb, prod
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as ct
import shutil
import subprocess
import numpy as np

start = monotonic()
P = 998244353
u = np.uint64
W = [[0]+[pow((1-pow(q,j,P)) % P,-1,P) for j in range(1,33)] for q in (3,9)]
den = tuple(prod(1-pow(q,j,P) for j in range(1,33)) % P for q in (3,9))
print("D32 residues:", den, flush=True)
assert all(den)

# Let C_r be the sum of S_{T[U]} over r-vertex sets U with connected
# complement. At a primitive (32-r)th root zeta, for r<16,
# (1-q^(32-r))*S_T evaluated at zeta equals (-1)^(31-r)*C_r(zeta).
# This follows by fixing the unique large component in edge inclusion-exclusion.
# D_r*C_r has degree <= r*(r-1)/2. For r=1,2,3 this is strictly less
# than phi(31), phi(30), phi(29), respectively. Thus S_T determines
# C_1,C_2,C_3 as rational functions, not just at those roots.
#
# Orient away from the centroid(s), ignoring the central edge. Let n_i
# count fringe subtrees of size i. Modulo t^4 the pruning polynomial for
# a limb A is B_A = prod B_child + t^|A| S_A. The global polynomial is
# prod B_limb, with coefficients C_r. In its logarithm, the contribution
# from a fringe subtree A is log(1+t^|A| S_A/prod B_child).
# At order i, a size-i fringe subtree contributes S_A; smaller sizes
# contribute only terms already determined by n_1,...,n_(i-1), for i<=3.
# There is one unrooted tree at each size 1,2,3 and one rooted tree at
# each size 1,2. Hence (n_1,n_2,n_3) is an S_T-invariant. Each complete
# stratum can be cleared independently, including against prior runs.

forest = [1]+[0]*31
R = [0]
for k in range(1,17):
    R.append(forest[k-1])
    if k < 16:
        forest = [sum(comb(R[k]+j-1,j)*forest[i-k*j] for j in range(i//k+1))
                  for i in range(32)]
code = [None,np.array([2],dtype=u)]
last = [None,np.zeros(1,dtype=np.int8)]
idx = [None,np.zeros(1,dtype=np.int32)]
# No carry in any digit, even in a forest on 31 vertices.
unit = [0,1024,32,1]+[0]*30
sig = [None,np.array([1024],dtype=np.int32)]
F = [[None,np.ones((1,1),dtype=np.uint32)] for w in W]
S = [[None,np.array([w[1]],dtype=np.uint32)] for w in W]
for n in range(2,17):
    code.append(np.empty(R[n],dtype=u))
    last.append(np.empty(R[n],dtype=np.int8))
    idx.append(np.empty(R[n],dtype=np.int32))
    sig.append(np.empty(R[n],dtype=np.int32))
    for f in F:
        f.append(np.empty((R[n],n),dtype=np.uint32))
    pos = 0
    for k in range(1,n):
        t = n-k
        e = np.flatnonzero(last[t]<=k)
        lo = np.where(last[t][e]==k,idx[t][e],0)
        mult = R[k]-lo.astype(np.int64)
        m = int(mult.sum())
        if not m:
            continue
        ii = np.repeat(e,mult)
        jj = np.arange(m)-np.repeat(np.cumsum(mult)-mult-lo,mult)
        for o in range(0,m,4096):
            i,j = ii[o:o+4096],jj[o:o+4096]
            sl = slice(pos,pos+len(i))
            code[n][sl] = (((code[t][i]>>1)<<(2*k))|code[k][j])<<1
            last[n][sl],idx[n][sl] = k,j
            sig[n][sl] = sig[t][i]+sig[k][j]+unit[n]-unit[t]
            for f,s in zip(F,S):
                x = f[t][i].astype(u)
                h = np.column_stack((s[k][j],P-f[k][j])).astype(u)
                y = np.zeros((len(i),n),dtype=u)
                for d in range(t):
                    y[:,d:d+k+1] += x[:,d,None]*h
                f[n][sl] = y%P
            pos += len(i)
    assert pos == R[n] == np.unique(code[n]).size
    for f,s,w in zip(F,S,W):
        s.append((f[n].astype(u)@np.array(w[1:n+1],dtype=u)%P).astype(np.uint32))
del x,h,y,ii,jj

# Independent exact census of every joint stratum, not by enumerating
# unlabeled 32-vertex trees. Use x*d(log H)/dx for the multiset series.
freq = [None]+[dict(zip(map(int,z),map(int,v))) for z,v in
                (np.unique(s,return_counts=True) for s in sig[1:])]
der = [Counter() for _ in range(32)]
for k in range(1,16):
    for v,m in freq[k].items():
        for j in range(1,31//k+1):
            der[k*j][v*j] += k*m
H = [Counter({0:1})]
for n in range(1,32):
    z = Counter()
    for d in range(1,n+1):
        for v,m in der[d].items():
            for e,b in H[n-d].items():
                z[v+e] += m*b
    assert all(m%n==0 for m in z.values())
    H.append(Counter({v:m//n for v,m in z.items()}))
UC,BC = H[31],Counter()
for v,m in freq[16].items():
    BC[2*v] += comb(m+1,2)
    for e,b in freq[16].items():
        if v<e:
            BC[v+e] += m*b
pop = UC+BC
def triple(v):
    return v//1024,(v//32)%32,v%32
assert (sum(UC.values()),sum(BC.values())) == (82270184950,27702225271)
print("global joint strata:",len(pop),"singleton strata:",sum(n==1 for n in pop.values()),
      "possible unordered pairs after structural partition:",
      sum(comb(n,2) for n in pop.values()),flush=True)

# Choose *whole* joint strata from the as-yet unresolved leaf range.
# Work smallest first; in particular this tests extreme structural types
# throughout the middle of the order-32 census, not just another leaf tail.
# Bound the packed residue array at 40 million uint64s; no disk data files.
eligible = sorted((v for v in pop if 10<=v//1024<=20),key=lambda v:(pop[v],v))
chosen = []
N = 0
for v in eligible:
    if N+pop[v] > 40_000_000:
        break
    chosen.append(v)
    N += pop[v]
target = set(chosen)
print("selected:",len(chosen),"strata;",N,"trees; largest selected (count, triple):",
      (pop[chosen[-1]],triple(chosen[-1])),"U, B:",
      sum(UC[v] for v in chosen),sum(BC[v] for v in chosen),flush=True)

@cache
def count(pr):
    return prod(comb(R[k]+m-1,m) for k,m in Counter(pr).items())
def parts(n,k=1):
    if not n:
        yield ()
    for i in range(k,min(15,n)+1):
        for t in parts(n-i,i):
            yield (i,)+t

plans = []
for pr in parts(31):
    m = pr.count(1)
    r = pr[m:]
    a,b = min(((r[:i],r[i:]) for i in range(len(r)+1)),
              key=lambda ab:(max(map(count,ab)),count(ab[0])*count(ab[1]),
                             abs(sum(ab[0])-sum(ab[1]))))
    plans.append((m,a,b))
assert len(plans)==6158

@cache
def table(k,j):
    return np.array([comb(i,j) for i in range(R[k]+j-1)],dtype=np.int64)
def decode(part,ranks):
    rank = np.array(ranks,dtype=np.int64,copy=True)
    ids = []
    for k,m in Counter(part).items():
        base = comb(R[k]+m-1,m)
        r = rank%base
        rank //= base
        if m==1:
            ids.append(r)
        else:
            group = []
            for j in range(m,0,-1):
                tab = table(k,j)
                v = np.searchsorted(tab,r,side="right")-1
                group.append(v-j+1)
                r = r-tab[v]
            ids.extend(reversed(group))
    assert not np.any(rank)
    return ids

from functools import lru_cache
@lru_cache(maxsize=32)
def group_index(part):
    if len(part)==1:
        v = sig[part[0]]
    else:
        n = count(part)
        v = np.zeros(n,dtype=np.int32)
        for i in range(0,n,8192):
            r = np.arange(i,min(i+8192,n))
            for k,j in zip(part,decode(part,r)):
                v[i:i+len(r)] += sig[k][j]
    order = np.argsort(v,kind="stable").astype(np.int32)
    vs = v[order]
    starts = np.r_[0,np.flatnonzero(np.diff(vs))+1]
    ends = np.r_[starts[1:],len(v)]
    return vs[starts],order,starts,ends

@cache
def kernels(bic,m,a,b):
    if bic:
        return [np.array([[(w[i]*w[j]-w[i+j])%P for j in range(1,17)]
                          for i in range(1,17)],dtype=u) for w in W]
    out = []
    for w in W:
        v = [sum((-1)**j*comb(m,j)*pow(w[1],m-j,P)*w[1+d+j]
                 for j in range(m+1))%P for d in range(a+b+1)]
        out.append(np.array([v[i:i+b+1] for i in range(a+1)],dtype=u))
    return out

def features(part,ranks):
    if part==(16,):
        return ranks,ranks,[f[16][ranks] for f in F]
    ids = decode(part,ranks)
    out = []
    for f,s in zip(F,S):
        x = np.ones((len(ranks),1),dtype=u)
        for k,r in zip(part,ids):
            h = np.column_stack((s[k][r],P-f[k][r])).astype(u)
            y = np.zeros((len(ranks),x.shape[1]+k),dtype=u)
            for i in range(k+1):
                y[:,i:i+x.shape[1]] += h[:,i,None]*x
            x = y%P
        out.append(x.astype(np.uint32))
    return (ids[0],ids[-1],out) if ids else (ranks,ranks,out)

# The join only visits admitted group pairs. Pretransform one side with
# the Hankel kernel; the remaining operation is an exact short dot.
# A record's pair of *side ranks* can be returned on demand without
# storing one per tree in the main sieve.
cpp = r'''
#include <cstdint>
using U=uint32_t; using V=uint64_t;
constexpr U P=998244353;
static inline U dot(const U*x,const U*y,int d){
    V s=0; U z=0;
    for(int k=0;k<d;k++){
        s+=V(x[k])*y[k];
        if((k&15)==15){z+=s%P;s=0;}
    }
    return (s%P+z)%P;
}
extern "C" int join(const U*a,const U*b,const U*c,const U*d,
 const int*last,const int*first,int na,int nb,int dim,int constraint,
 V*out,V*records,const V*want,int nw){
    int n=0;
    for(int i=0;i<na;i++)for(int j=0;j<nb;j++){
        if(constraint && last[i]>first[j])continue;
        V x=(V(dot(a+i*dim,c+j*dim,dim))<<32)|
              dot(b+i*dim,d+j*dim,dim);
        if(nw){int k=0;while(k<nw && want[k]!=x)k++;if(k==nw)continue;}
        out[n]=x;
        if(nw)records[n]=(V(i)<<32)|U(j);
        n++;
    }
    return n;
}
'''
def transform(x,k):
    z = np.zeros((len(x),k.shape[1]),dtype=u)
    for i in range(0,x.shape[1],16):
        z += x[:,i:i+16].astype(u)@k[i:i+16]%P
    return np.ascontiguousarray(z%P,dtype=np.uint32)

flag = np.zeros(32768,dtype=bool)
flag[chosen] = True
want_leaf = {v//1024 for v in chosen}
def chunks(pid):
    bic = pid==-1
    m,a,b = (0,(16,),(16,)) if bic else plans[pid]
    low,high = m+len(a)+len(b),m+sum(k-1 for k in a+b)
    if not any(low<=l<=high for l in want_leaf):
        return
    av,ar,al,ae = group_index(a)
    bv,br,bl,be = group_index(b)
    sums = (1024*m+av[:,None]+bv[None,:])
    ix,jx = np.nonzero(flag[sums])
    if bic:
        keep = ix<=jx
        ix,jx = ix[keep],jx[keep]
    if not len(ix):
        return
    K = kernels(bic,m,sum(a),sum(b))
    # A side group may be reused by many opposite groups in this profile.
    @lru_cache(maxsize=24)
    def side(left,g,off):
        part,order,begin,end = (a,ar,al,ae) if left else (b,br,bl,be)
        ranks = order[begin[g]+off:min(begin[g]+off+512,end[g])]
        first,last,f = features(part,ranks)
        x = [transform(t,k) for t,k in zip(f,K)] if left else f
        return ranks,np.ascontiguousarray(last if left else first,dtype=np.int32),x
    for i,j in zip(ix,jx):
        constraint = i==j if bic else bool(a and b and a[-1]==b[0])
        for off in range(0,int(ae[i]-al[i]),512):
            ai,last,A = side(True,i,off)
            for o in range(off if bic and i==j else 0,int(be[j]-bl[j]),512):
                bj,first,B = side(False,j,o)
                if constraint and last.min()>first.max():
                    continue
                yield int(sums[i,j]),ai,bj,last,first,A,B,int(constraint)
    side.cache_clear()

def encoding(pid,i,j):
    if pid==-1:
        return "B",tuple(sorted((int(code[16][i]),int(code[16][j]))))
    m,a,b = plans[pid]
    ids = decode(a,[i])+decode(b,[j])
    return "U",tuple(sorted((2,)*m+tuple(int(code[k][v[0]]) for k,v in zip(a+b,ids))))

@cache
def children(word):
    depth = v = 0
    out = []
    for ch in bin(word)[3:-1]:
        v = 2*v+int(ch)
        depth += 1 if ch=="1" else -1
        if not depth:
            out.append(v)
            v = 0
    assert not depth
    return tuple(out)
def coeff(tree,w):
    bits = comb(w+31,31).bit_length()+1
    mask = (1<<((w+1)*bits))-1
    @cache
    def cond(kids):
        row = [1<<(i*bits) for i in range(w+1)]
        for t in kids:
            s,f = cond(children(t))
            row = [v*(s-z)&mask for v,z in zip(row,f)]
        return sum(row)&mask,row
    typ,enc = tree
    v = cond(enc if typ=="U" else children(enc[0])+(enc[1],))[0]
    cond.cache_clear()
    return [(v>>(bits*i))&((1<<bits)-1) for i in range(w+1)]

with TemporaryDirectory(prefix="ps32-joint-") as tmp:
    path = Path(tmp)
    (path/"j.cpp").write_text(cpp,encoding="ascii")
    cc = shutil.which("c++") or shutil.which("g++")
    assert cc,"C++ compiler unavailable"
    subprocess.run([cc,"-O3","-std=c++17","-shared","-fPIC",str(path/"j.cpp"),
                    "-o",str(path/"j.so")],check=True)
    lib = ct.CDLL(str(path/"j.so"))
    f = lib.join
    ptr = ct.c_void_p
    f.argtypes = [ptr]*6+[ct.c_int]*4+[ptr]*3+[ct.c_int]
    f.restype = ct.c_int
    out = np.empty(512*512,dtype=u)
    rec = np.empty_like(out)
    def runblock(z,wanted):
        _,ai,bj,last,first,A,B,con = z
        return f(*(x.ctypes.data for x in (*A,*B,last,first)),
                 len(ai),len(bj),B[0].shape[1],con,out.ctypes.data,
                 rec.ctypes.data,wanted.ctypes.data,len(wanted))
    keys = np.empty(N,dtype=u)
    empty = np.empty(0,dtype=u)
    seen = [Counter(),Counter()]
    offset = 0
    for pid in range(-1,len(plans)):
        for z in chunks(pid):
            n = runblock(z,empty)
            keys[offset:offset+n] = out[:n]
            offset += n
            seen[int(pid==-1)][z[0]] += n
    assert offset==N
    assert all((seen[0][v],seen[1][v])==(UC[v],BC[v]) for v in chosen)
    keys.sort()
    def ties(both):
        runs = []
        for i in range(0,N-1,1<<19):
            j = min(i+(1<<19),N-1)
            d = keys[i:j]^keys[i+1:j+1]
            hit = np.flatnonzero(d==0 if both else d<(1<<32))
            if len(hit):
                runs.append(i+hit)
        if not runs:
            return 0,empty
        hit = np.concatenate(runs)
        start = np.r_[0,np.flatnonzero(np.diff(hit)!=1)+1]
        lengths = np.diff(np.r_[start,len(hit)])+1
        return int((lengths*(lengths-1)//2).sum()),keys[hit[start]] if both else empty
    n1,_ = ties(False)
    n2,wanted = ties(True)
    print("verified U,B:",sum(seen[0].values()),sum(seen[1].values()),
          "q=3 ties:",n1,"both-point ties:",n2,
          "SHA256 sorted little-endian uint64:",
          sha256(keys.astype("<u8",copy=False).data).hexdigest(),flush=True)
    del keys
    if n2:
        from collections import defaultdict
        from itertools import combinations
        trees = defaultdict(list)
        for pid in range(-1,len(plans)):
            for z in chunks(pid):
                n = runblock(z,wanted)
                for key,ij in zip(out[:n],rec[:n]):
                    i,j = divmod(int(ij),1<<32)
                    trees[int(key)].append(encoding(pid,int(z[1][i]),int(z[2][j])))
        assert sum(comb(len(g),2) for g in trees.values())==n2
        for key,g in trees.items():
            for a,b in combinations(g,2):
                assert a!=b
                for w in (16,32,64,128,256,496):
                    x,y = coeff(a,w),coeff(b,w)
                    d = next((i for i in range(w+1) if x[i]!=y[i]),None)
                    if d is not None:
                        print("DIFFERENT",divmod(key,1<<32),a,b,d,x[d],y[d],flush=True)
                        break
                else:
                    for j in range(1,33):
                        for i in range(496,j-1,-1):
                            x[i]-=x[i-j]
                    print("COUNTEREXAMPLE",a,b,"numerator ascending:",x,flush=True)
print("disjoint certified coverage including previous complete leaf strata:",
      1290720237+N,"remaining:",109972410221-1290720237-N,
      "seconds:",round(monotonic()-start,2))
```
