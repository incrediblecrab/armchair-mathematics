```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes as ct
import shutil, subprocess, time
import numpy as np

start = time.monotonic()

def lr(a, b, c, cap=12, witnesses=False):
    if sum(a)+sum(b) != sum(c) or any(x>y for x,y in zip(a,c)):
        return [] if witnesses else 0
    cells = [(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    grid = [[0]*n for n in c]
    used = [0]*len(b)
    count = 0
    out = []
    def visit(k):
        nonlocal count
        if k == len(cells):
            count += 1
            if witnesses:
                out.append(tuple(tuple(row[l:]) for row,l in zip(grid,a)))
            return
        i,j = cells[k]
        lo = grid[i-1][j]+1 if i else 1
        hi = grid[i][j+1] if j+1<c[i] else len(b)
        for t in range(lo-1,min(hi,i+1)):
            if used[t] == b[t] or (t and used[t] == used[t-1]): continue
            grid[i][j] = t+1
            used[t] += 1
            visit(k+1)
            used[t] -= 1
            if count == cap: return
    visit(0)
    return out if witnesses else count

H = []
for r in range(1,8):
    S = list(combinations(range(1,9),r))
    P = {i:tuple(x-j for j,x in reversed(list(enumerate(i,1)))) for i in S}
    C = {i:tuple(8*sum(k<=j for k in i)-r*j for j in range(1,8)) for i in S}
    by = {}
    for i in S: by.setdefault(sum(P[i]),[]).append(i)
    for ix,i in enumerate(S):
        for j in S[ix:]:
            for k in by.get(sum(P[i])+sum(P[j]),()):
                if lr(P[i],P[j],P[k],2) != 1: continue
                l = tuple(9-x for x in k[::-1])
                H.append(C[i]+C[j]+C[l])
                if i != j: H.append(C[j]+C[i]+C[l])
H = np.array(H,dtype=np.int16)
assert H.shape == (8499,21)
cuts = [[j+1 for j in range(7) if m>>j&1] for m in range(128)]
blocks = [tuple(b-a for a,b in zip([0]+s,s+[8])) for s in cuts]
cost = [sum(k*(k-1)//2 for k in B) for B in blocks]
rev = [int(f"{m:07b}"[::-1],2) for m in range(128)]
pats = [p for p in combinations_with_replacement(range(128),3)
        if sum(cost[m] for m in p)==13 and p<=tuple(sorted(rev[m] for m in p))]
assert len(pats)==10933

# An exact, finite minimum-degree slice of the requested Hilbert basis:
# for EACH pattern enumerate ALL strict boundaries of smallest total gap
# sum. Every one is degree-one indecomposable, since any nonzero closed
# residual strictly decreases that sum. This does not assume the two
# outstanding representatives can be recognized by their orbit sizes.
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
struct Search {
    int d,n,E,cap,depth=0,found=0;
    const int16_t *A;
    const int32_t *w;
    int16_t *out;
    std::vector<int> base,mx,sl,active,stack,x;
    std::vector<unsigned char> reach;
    long long nodes=0;
    bool stopped=false;
    Search(int d,int n,int E,int cap,const int16_t *A,const int32_t *w,int16_t *out):
        d(d),n(n),E(E),cap(cap),A(A),w(w),out(out),base(n),mx(n*d),
        sl(n),stack(E+1),x(d,1),reach((E+1)*(d+1)) {
        for(int i=0;i<n;++i) {
            for(int j=0;j<d;++j) base[i]+=A[i*d+j];
            for(int j=d-1;j>=0;--j)
                mx[i*d+j]=j==d-1 ? A[i*d+j] : std::max<int>(A[i*d+j],mx[i*d+j+1]);
        }
        for(int j=0;j<=d;++j) reach[j]=1;
        for(int e=1;e<=E;++e) for(int j=d-1;j>=0;--j) {
            unsigned v=reach[(e-1)*(d+1)+j], k=w[j];
            reach[e*(d+1)+j]=reach[e*(d+1)+j+1] | (((v<<k)|(v>>(8-k)))&255);
        }
    }
    void dfs(int j,int rem,int residue) {
        if(++nodes>30000000) { stopped=true; return; }
        if(!(reach[rem*(d+1)+j] & (1u<<((-residue)&7)))) return;
        for(int i:active) if(sl[i]+rem*mx[i*d+j]<8) return;
        if(!rem) {
            for(int i=0;i<n;++i) {
                int v=base[i];
                for(int s=0;s<depth;++s) v+=A[i*d+stack[s]];
                if(v<8) {
                    active.push_back(i); sl[i]=v;
                    return;
                }
            }
            if(found<cap) for(int k=0;k<d;++k) out[found*d+k]=x[k];
            ++found;
            return;
        }
        for(int k=j;k<d && !stopped;++k) {
            stack[depth++]=k; ++x[k];
            for(int i:active) sl[i]+=A[i*d+k];
            dfs(k,rem-1,(residue+w[k])&7);
            // Includes any new violated inequalities discovered below.
            for(int i:active) sl[i]-=A[i*d+k];
            --x[k]; --depth;
        }
    }
    int run(int *shell) {
        int residue=0; for(int j=0;j<d;++j) residue+=w[j];
        for(int e=0;e<=E;++e) {
            bool impossible=false;
            for(int i=0;i<n;++i) if(base[i]+e*mx[i*d]<8) {impossible=true;break;}
            if(impossible) continue;
            dfs(0,e,residue&7);
            if(stopped) return -1;
            if(found) { *shell=e; return found; }
        }
        return 0;
    }
};
extern "C" int firstshell(int d,int n,int E,int cap,const int16_t *A,
                          const int32_t *w,int16_t *out,int *shell) {
    return Search(d,n,E,cap,A,w,out).run(shell);
}
'''
def triple(cols,x):
    g = [0]*21
    for j,v in zip(cols,x): g[j]=int(v)
    W = [tuple(sum(g[7*k+i:7*k+7]) for i in range(8)) for k in range(3)]
    d,rest = divmod(sum(map(sum,W)),8)
    a,c,b = sorted(W,key=sum,reverse=True)
    nu = tuple(d-y for y in c[::-1])
    assert not rest and nu[-1]>=0
    return a,b,nu

hist, coeffs, minima, canonical = Counter(), Counter(), Counter(), Counter()
unresolved, small = [], []
record = weakest = None
with TemporaryDirectory(prefix="s8_min_") as tmp:
    path=Path(tmp)
    (path/"search.cpp").write_text(cpp)
    compiler=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert compiler, "no local C++ compiler"
    subprocess.run([compiler,"-O3","-std=c++14","-fPIC","-shared",str(path/"search.cpp"),
                    "-o",str(path/"search.so")],check=True)
    fn=ct.CDLL(str(path/"search.so")).firstshell
    arr16=np.ctypeslib.ndpointer(np.int16,flags="C_CONTIGUOUS")
    arr32=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
    fn.argtypes=[ct.c_int]*4+[arr16,arr32,arr16,ct.POINTER(ct.c_int)]
    fn.restype=ct.c_int
    for ip,p in enumerate(pats):
        cols=[7*k+j-1 for k,m in enumerate(p) for j in cuts[m]]
        A=np.ascontiguousarray(H[:,cols])
        w=np.array([j%7+1 for j in cols],dtype=np.int32)
        d=len(cols)
        # Adjacent block-size sums give an inexpensive proposed upper
        # bound. Use it ONLY when it is itself verified strictly feasible.
        ac=np.array([u+v for m in p for u,v in zip(blocks[m],blocks[m][1:])],dtype=np.int32)
        assert int(w@ac)%8==0
        acok=bool((A@ac).min()>=8)
        canonical[acok]+=1
        E=int(ac.sum())-d if acok else 12
        cap=128
        while True:
            out=np.empty((cap,d),dtype=np.int16); shell=ct.c_int(-1)
            n=fn(d,len(A),E,cap,A,w,out,ct.byref(shell))
            if n<=cap: break
            cap=n
        if n<=0:
            unresolved.append((p,E,"node budget" if n<0 else "no strict through bound",acok))
            continue
        e=shell.value; hist[e]+=1
        least=12
        for x in out[:n]:
            assert int(w@x)%8==0 and sum(map(int,x))==e+d and min(x)>=1
            tr=triple(cols,x)
            count=lr(*tr)
            coeffs[e,count]+=1
            least=min(least,count)
            if weakest is None or count<weakest[0]:
                weakest=(count,p,e,tuple(map(int,x)),tr)
            if record is None or e>record[0]:
                record=(e,p,tuple(map(int,x)),tr,count)
            if count<4: small.append((p,e,x.tolist(),tr,count))
        minima[least]+=1
        if (ip+1)%2000==0:
            print("patterns",ip+1,"minimum-shell generators",sum(coeffs.values()),
                  "unresolved",len(unresolved),"seconds",round(time.monotonic()-start,1),flush=True)

print("strict canonical test",dict(canonical),"patterns at each minimum excess",sorted(hist.items()))
print("ALL minimum-shell generators by (excess,capped LR count)",sorted(coeffs.items()))
print("per-pattern weakest coefficient histogram (12 means >=12)",sorted(minima.items()))
print("unresolved",len(unresolved),unresolved[:24])
print("below four",len(small),small[:10])
print("highest minimum excess example",record)
if weakest:
    count,p,e,x,tr=weakest
    print("weakest example",weakest,"witnesses",lr(*tr,cap=4,witnesses=True))
print("elapsed",round(time.monotonic()-start,1))
```
