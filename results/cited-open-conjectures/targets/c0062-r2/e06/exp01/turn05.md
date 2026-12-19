```python
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product
from math import factorial, prod
from pathlib import Path
import ctypes, subprocess, tempfile, time
import numpy as np

start = time.monotonic()
n = 14
@cache
def parts(n, m=14):
    if not n:
        return ((),)
    return tuple((v,)+u for v in range(min(m,n),0,-1) for u in parts(n-v,v))
P = sorted(parts(n))
m = len(P)

@cache
def character(x, rho):
    if not rho:
        return int(not x)
    beads = tuple(x[i]+n-1-i if i<len(x) else n-1-i for i in range(n))
    s = 0
    for b in beads:
        c = b-rho[0]
        if c<0 or c in beads:
            continue
        new = sorted((set(beads)-{b})|{c}, reverse=True)
        z = tuple(v for i,a in enumerate(new) if (v:=a-n+1+i))
        s += (-1)**sum(c<a<b for a in beads)*character(z,rho[1:])
    return s

X = np.array([[character(x,r) for r in P] for x in P],dtype=np.int64)
def class_size(r):
    return factorial(n)//prod(v**e*factorial(e) for v,e in Counter(r).items())
cl = list(map(class_size,P))
assert np.array_equal((X*np.array(cl))@X.T,np.eye(m,dtype=np.int64)*factorial(n))

# Q'_mu via the creation operator H_a = sum_i t^i S_{a+i} h_i^perp.
# S_b s_rho is the straightened Schur determinant s_(b,rho).
@cache
def interlace(x):
    return tuple(tuple(v for v in u if v) for u in
                 product(*(range((x+(0,))[i+1],v+1) for i,v in enumerate(x))))
@cache
def straighten(seq):
    b = [v-i for i,v in enumerate(seq)]
    if len(set(b))<len(b):
        return (),0
    sign = (-1)**sum(v<w for i,v in enumerate(b) for w in b[i+1:])
    return tuple(a+i for i,a in enumerate(sorted(b,reverse=True)) if a+i),sign

bits = 112
base = 1<<bits
@cache
def Qp(mu):
    if not mu:
        return {():1}
    out = Counter()
    for nu,c in Qp(mu[1:]).items():
        for rho in interlace(nu):
            h = sum(nu)-sum(rho)
            v,sign = straighten((mu[0]+h,)+rho)
            if sign:
                out[v] += sign*(c<<(bits*h))
    return {x:v for x,v in out.items() if v}
K = [[Qp(y).get(x,0) for y in P] for x in P]

@cache
def off(L):
    return (base//2)*((base**L-1)//(base-1))
def unpack(z):
    if not z:
        return []
    L = (abs(z).bit_length()+bits-1)//bits+1
    w = bits//8
    raw = (z+off(L)).to_bytes(w*L,"little")
    a = [int.from_bytes(raw[i:i+w],"little")-base//2 for i in range(0,len(raw),w)]
    while a and not a[-1]:
        a.pop()
    return a
def pack(v):
    c = 0
    for a in reversed(v):
        c = (c<<bits)+int(a)
    return c
Knorm = 0
for i in range(m):
    assert K[i][i] == 1 and not any(K[i][i+1:])
    for w in K[i][:i+1]:
        p = unpack(w)
        assert all(v>=0 for v in p)
        Knorm=max(Knorm,sum(p))
assert m*2**63*factorial(n)<base//2 and Knorm<=factorial(n)

def gram(k):
    D = (k-1)*n
    weights = []
    for r in P:
        p = [1]
        for j in r:
            v = [0]*(len(p)+(k-1)*j)
            for s,c in enumerate(p):
                for a in range(k):
                    v[s+a*j]+=c
            p = v
        weights.append(p)
    mx = [int(v) for v in np.max(np.abs(X),axis=0)]
    G = []
    for d in range(D+1):
        a = [cl[j]*weights[j][d] for j in range(m)]
        useobj = sum(a[j]*mx[j]**2 for j in range(m)) >= 2**63
        M = (X*np.array(a,dtype=object if useobj else np.int64))@X.T
        assert np.all(M%factorial(n)==0)
        G.append((M//factorial(n)).astype(np.int64))
    G = np.ascontiguousarray(G)
    assert np.array_equal(G[0],np.eye(m,dtype=np.int64))
    assert int(np.max(np.abs(G)))*m*D*2**63<2**126
    return G

def hooks(x,k):
    p = [1]
    for i,v in enumerate(x):
        for j in range(v):
            l = sum(w>j for w in x[i+1:])
            h = k*(v-j-1)+l+1
            q = [0]*(len(p)+h-1)
            for a,c in enumerate(p):
                for s in range(h):
                    q[a+s]+=c
            p = q
    return p

cpp = r'''
#include <algorithm>
#include <cstdint>
#include <limits>
#include <vector>
extern "C" int row(const int64_t* G, int D, int m, int i, int lastdiag,
                   int64_t* R, int cap){
    std::vector<__int128_t> v(i);
    int last=lastdiag;
    for(int d=0;d<cap;d++){
        std::fill(v.begin(),v.end(),0);
        for(int h=1;h<=std::min(d,D);h++){
            const int64_t* prev=R+(d-h)*(i+1);
            const int64_t* g=G+h*m*m;
            for(int l=0;l<=i;l++,g+=m) if(prev[l]){
                const int64_t c=prev[l];
                for(int j=0;j<i;j++) v[j]-=(__int128_t)c*g[j];
            }
        }
        for(int j=0;j<i;j++){
            if(v[j]>INT64_MAX||v[j]<INT64_MIN) return -1;
            R[d*(i+1)+j]=(int64_t)v[j];
            if(v[j])last=std::max(last,d);
        }
        if(d>=last+D)return last;
    }
    return -2;
}
'''
with tempfile.TemporaryDirectory(dir=".") as name:
    w = Path(name).resolve()
    (w/"gs.cpp").write_text(cpp)
    subprocess.run(["c++","-O3","-std=c++17","-shared","-fPIC",str(w/"gs.cpp"),
                    "-o",str(w/"gs.so")],check=True)
    row = ctypes.CDLL(str(w/"gs.so")).row
    ptr = np.ctypeslib.ndpointer(np.int64,flags="C_CONTIGUOUS")
    row.argtypes = [ptr,ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.c_int,ptr,ctypes.c_int]
    for k in (2,3):
        G = gram(k)
        stats = Counter()
        digest = sha256()
        example = None
        for i,x in enumerate(P):
            h = hooks(x,k)
            cap = 600
            R = np.zeros((cap,i+1),np.int64)
            R[:len(h),i] = h
            # R*G has zero Schur coordinates below the diagonal.
            # G(0)=Id determines the next coefficient; D zero time slices
            # beyond the diagonal support certify termination, not truncation.
            last = row(G,len(G)-1,m,i,len(h)-1,R,cap)
            assert last>=0,(k,x,last)
            rs = [pack(v) for v in R[:last+1].T]
            for j,y in enumerate(P):
                c = unpack(sum(rs[l]*K[l][j] for l in range(j,i+1)))
                digest.update(len(c).to_bytes(2,"little"))
                digest.update(b"".join(v.to_bytes(16,"little",signed=True) for v in c))
                dominated = all(sum(x[:r])>=sum(y[:r]) for r in range(1,len(y)+1))
                assert bool(c)==dominated
                if not c:
                    continue
                lo = next(d for d,v in enumerate(c) if v)
                stats["entries"]+=1
                stats["positive"]+=sum(v>0 for v in c)
                stats["negative"]+=sum(v<0 for v in c)
                stats["internal zero"]+=sum(v==0 for v in c[lo:])
                stats["nonmonic"]+=int(c[-1]!=1)
                stats["maximum coefficient"]=max(stats["maximum coefficient"],max(c))
                if min(c)<0 and example is None:
                    example=(x,y,k,next((d,v) for d,v in enumerate(c) if v<0))
        print("exact Schur Gram-Schmidt",k,dict(stats),"first negative",example,
              "matrix SHA256",digest.hexdigest(),"elapsed",round(time.monotonic()-start,1),flush=True)
```
