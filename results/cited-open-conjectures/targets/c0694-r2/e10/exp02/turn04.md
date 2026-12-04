```python
import itertools as it
import hashlib
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix

start = time.monotonic()
w = Path(tempfile.mkdtemp(prefix="h13-repair-"))
U = np.uint64
I = U(sum(i << (4*i) for i in range(16)))
P = np.array([1 << (4*i) for i in range(16)], dtype=U)
T = list(it.combinations(range(16), 2))
mm = np.arange(65536, dtype=np.int32) & 8191
best = np.argmin(np.stack([((mm << r | mm >> (13-r)) & 8191)
                           for r in range(13)]), axis=0)
wt = np.array([x.bit_count() for x in range(65536)], dtype=np.uint8)
sb = np.array([int(bool(b & 15)) + 2*int(bool(b >> 4))
               for b in range(256)], dtype=np.uint16)
lut = np.empty((13,8,256), dtype=U)
for r in range(13):
    g = [(i+r)%13 if i < 13 else i for i in range(16)]
    for j in range(8):
        lut[r,j] = [(g[b&15] << (4*g[2*j])) | (g[b>>4] << (4*g[2*j+1]))
                    for b in range(256)]

def octets(x):
    return np.ascontiguousarray(x,dtype=U).view(np.uint8).reshape(-1,8)

def mask(x):
    b = octets(x)
    s = np.zeros(len(b),dtype=np.uint16)
    for j in range(8):
        s |= sb[b[:,j]] << (2*j)
    return s

def conj(x,r):
    b = octets(x)
    z = np.zeros(len(b),dtype=U)
    for j in range(8):
        z |= lut[r,j,b[:,j]]
    return z

def canon(x):
    return conj(x,best[mask(x^I)])

def swap(x,i,j):
    q = ((x>>(4*i)) ^ (x>>(4*j))) & U(15)
    return x ^ (q<<(4*i)) ^ (q<<(4*j))

def find(keys,x):
    j = np.searchsorted(keys,x)
    ok = (j<len(keys)) & (keys[np.minimum(j,len(keys)-1)]==x)
    return ok,j

def ncycles(p):
    seen = 0
    n = 0
    for i in range(len(p)):
        if not (seen>>i & 1):
            n += 1
            while not (seen>>i & 1):
                seen |= 1<<i
                i = p[i]
    return n

def templates(d,k):
    return np.array([p for p in it.permutations(range(k))
                     if all(i!=j for i,j in enumerate(p)) and k-ncycles(p)==d],
                    dtype=np.uint8).reshape(-1,k)

def chunks(d,k,ps):
    for m in np.flatnonzero((best==0) & (wt==k)):
        a = np.array([i for i in range(16) if int(m)>>i & 1])
        yield I ^ ((a[ps]^a).astype(U) @ P[a])

def shell(d):
    return np.sort(np.concatenate([v for k in range(d+1,2*d+1)
                                   for v in chunks(d,k,templates(d,k))]))

old = Path("/tmp/s16-h13-s8909lrg/data.npz")
if old.is_file():
    with np.load(old) as f:
        R,C,ptr,col,L = (f[n] for n in ("R","C","ptr","col","L"))
else:
    R,C = shell(3),shell(4)
    safe = np.ones(len(C),dtype=bool)
    for r in range(1,7):
        safe &= wt[mask(C^conj(C,r))]>4
    C = C[safe]
    rr,cc = [],[]
    for i,j in T:
        ok,idx = find(C,canon(swap(R,i,j)))
        rr.append(np.flatnonzero(ok)); cc.append(idx[ok])
    rr,cc = np.concatenate(rr),np.concatenate(cc)
    A = coo_matrix((np.ones(len(rr),np.uint8),(rr,cc)),shape=(len(R),len(C))).tocsr()
    ptr,col = A.indptr,A.indices
    B = A.tocsc()
    ar = np.diff(B.indptr)
    L = np.full((len(C),10),len(R),dtype=np.int32)
    L[np.repeat(np.arange(len(C)),ar),np.arange(B.nnz)-np.repeat(B.indptr[:-1],ar)] = B.indices
assert (len(R),len(C),len(col))==(16800,376336,1952328)

# With no common lower neighbor, a conflicting length-four pair differs
# by two disjoint swaps both joining the same two cycles. Its supports
# coincide. Include every same-support conflict (redundancies are harmless).
er,ec = [],[]
for k in range(5,9):
    ps = templates(4,k)
    dist = np.count_nonzero(ps[:,None,:]!=ps[None,:,:],axis=2)
    a,b = np.nonzero((dist>0)&(dist<=4))
    for v in chunks(4,k,ps):
        ok,idx = find(C,v)
        keep = ok[a]&ok[b]
        er.append(idx[a[keep]].astype(np.int32))
        ec.append(idx[b[keep]].astype(np.int32))
er,ec = np.concatenate(er),np.concatenate(ec)
O = coo_matrix((np.ones(len(er),np.uint8),(er,ec)),shape=(len(C),len(C))).tocsr()
print("same-support directed conflicts",O.nnz,"largest degree",int(np.diff(O.indptr).max()),
      "setup seconds",round(time.monotonic()-start,1),flush=True)

for name,v in [("rowptr",ptr),("cols",col),("lower",L),("optr",O.indptr),("outer",O.indices)]:
    np.asarray(v,dtype="<i4").tofile(w/name)
initial = old.parent/"greedy.npy"
if initial.is_file():
    np.load(initial).astype("<i4").tofile(w/"initial")
else:
    (w/"initial").write_bytes(b"")
cpp = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <vector>
using namespace std;
constexpr int m=16800,n=376336;
vector<int> load(const char* s) {
    ifstream f(s,ios::binary|ios::ate); assert(f);
    size_t z=f.tellg(); vector<int>a(z/4); f.seekg(0);
    f.read((char*)a.data(),z); return a;
}
uint64_t state=130016;
uint32_t rnd() { state ^= state<<13;state ^= state>>7;state ^= state<<17;return state>>16; }
int main(int argc,char** argv){
    auto ptr=load("rowptr"),cols=load("cols"),L=load("lower"),op=load("optr"),oc=load("outer");
    auto initial=load(argc>2 ? argv[2] : "initial");
    int steps=atoi(argv[1]);
    if(argc>3)state=strtoull(argv[3],nullptr,10);
    vector<int> owner(m,-1),active(n),bad(m),pos(m),weight(m,16),sumw(n),seen(n),selected;
    for(int r=0;r<m;r++)pos[r]=bad[r]=r;
    for(int c=0;c<n;c++)for(int j=c*10;j<(c+1)*10 && L[j]!=m;j++)sumw[c]+=16;
    auto remove=[&](int c) {
        assert(active[c]);active[c]=0;
        for(int j=10*c;j<10*c+10 && L[j]!=m;j++){
            int r=L[j]; assert(owner[r]==c);owner[r]=-1;pos[r]=bad.size();bad.push_back(r);
        }
    };
    auto add=[&](int c){
        assert(!active[c]);active[c]=1;
        for(int j=10*c;j<10*c+10 && L[j]!=m;j++){
            int r=L[j];assert(owner[r]==-1);owner[r]=c;
            int k=pos[r],q=bad.back();bad[k]=q;pos[q]=k;bad.pop_back();pos[r]=-1;
        }
    };
    for(int c:initial)add(c);
    int record=m+1,last=0,stamp=0,at=0;
    auto save=[&](int i){
        record=bad.size();at=i;last=i;ofstream f("best",ios::binary);
        for(int c=0;c<n;c++)if(active[c])f.write((char*)&c,4);
    };
    save(0);
    for(int it=1;it<=steps && !bad.empty();it++){
        int r=bad[rnd()%bad.size()];
        ++weight[r];
        for(int j=ptr[r];j<ptr[r+1];j++)++sumw[cols[j]];
        if(!(it%100000)){
            for(int &v:weight)v=16+(v-16)/2;
            for(int c=0;c<n;c++){
                sumw[c]=0;for(int j=c*10;j<c*10+10 && L[j]!=m;j++)sumw[c]+=weight[L[j]];
            }
        }
        int opt=-1; long long best=-(1LL<<60);
        bool noisy=(rnd()%100<4);
        for(int j=ptr[r];j<ptr[r+1];j++){
            int c=cols[j]; ++stamp;
            int hurt=0,cnt=0;
            auto hit=[&](int a){
                if(a>=0 && seen[a]!=stamp){seen[a]=stamp;hurt+=sumw[a];cnt++;}
            };
            for(int k=10*c;k<10*c+10 && L[k]!=m;k++)hit(owner[L[k]]);
            for(int k=op[c];k<op[c+1];k++)if(active[oc[k]])hit(oc[k]);
            long long score=(long long)(sumw[c]-hurt)*32-48*cnt+(rnd()%(noisy?1600:112));
            if(score>best){best=score;opt=c;}
        }
        assert(opt>=0);
        for(int k=10*opt;k<10*opt+10 && L[k]!=m;k++)
            if(owner[L[k]]>=0)remove(owner[L[k]]);
        for(int k=op[opt];k<op[opt+1];k++)if(active[oc[k]])remove(oc[k]);
        add(opt);
        if((int)bad.size()<record)save(it);
        if(it-last>25000 && bad.size()>0){
            // Perturb, without ever accepting an intersecting pair of stars.
            for(int j=0;j<90;j++){int r0=rnd()%m;if(owner[r0]>=0)remove(owner[r0]);}
            last=it;
        }
    }
    printf("seed-walk steps %d best missing %d first reached %d final missing %zu\n",steps,record,at,bad.size());
}
'''
(w/"repair.cpp").write_text(cpp)
compiler = shutil.which("g++") or shutil.which("clang++")
assert compiler, "no local C++ compiler for the packing search"
subprocess.run([compiler,"-O3","-std=c++17","repair.cpp","-o","repair"],cwd=w,check=True)
print("workspace",w,"initial exists",initial.is_file(),flush=True)
best_missing = len(R)+1
for steps,seed in [(60000,130016),(150000,160013),(300000,130017),(400000,130018)]:
    if time.monotonic()-start > 185:
        break
    ans = subprocess.run([str(w/"repair"),str(steps),
                          "champion" if (w/"champion").is_file() else "initial",str(seed)],
                         cwd=w,check=True,capture_output=True,text=True)
    print(ans.stdout.strip(),flush=True)
    ids = np.fromfile(w/"best",dtype="<i4")
    words = C[ids]
    products = np.concatenate([canon(swap(words,i,j)) for i,j in T])
    assert len(np.unique(products))==len(products)
    ok,idx = find(R,products)
    missing = len(R)-int(ok.sum())
    if missing < best_missing:
        best_missing = missing
        ids.tofile(w/"champion")
        print("verified: orbit count, length-3 covered/missing, length-5 distinct, SHA256:",
              len(ids),int(ok.sum()),missing,int((~ok).sum()),
              hashlib.sha256(words.astype("<u8").tobytes()).hexdigest(),flush=True)
    if not missing:
        break
```
