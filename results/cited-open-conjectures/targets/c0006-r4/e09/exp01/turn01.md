```python
import os, shutil, subprocess, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="mc6-ap6-profiles-", dir=".")).resolve()
print("Work directory:", work, flush=True)
src = r"""
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
using U = uint32_t;
constexpr U ALL=(1u<<20)-1;
int w[20], cnt[4], words;
U ranks[4];
int pass[9], budget[9];
FILE *out;

bool forcedAP(const U *L) {
    // L[e] contains the forced-blue neighbours strictly before e.
    U hasCloser[20], seen=0;
    for(int e=0;e<20;++e) {
        hasCloser[e]=seen;
        seen |= L[e];
    }
    U bWithOuter=0;
    for(int e=19;e>=0;--e) {
        U b=L[e]&bWithOuter;
        if(b) {
            U least=b&-b;
            // a<b<c<d<e<f: af,bf and be are accounted for.
            if(L[e]&hasCloser[e]&~(least|(least-1))) return true;
        }
        bWithOuter |= L[e]&(L[e]-1);
    }
    return false;
}
bool brute(const U *L) {
    for(int a=0;a<15;++a)for(int b=a+1;b<16;++b)
    for(int c=b+1;c<17;++c)for(int d=c+1;d<18;++d)
    if((L[d]>>c)&1)for(int e=d+1;e<19;++e)
    if(((L[e]>>c)&(L[e]>>b))&1)for(int f=e+1;f<20;++f)
    if(((L[f]>>b)&(L[f]>>a))&1)return true;
    return false;
}
void leaf() {
    ++words;
    U adj[20], ge=0, le=ALL, G[4], S[4];
    for(int i=3;i>=0;--i){ge|=ranks[i];G[i]=ge;}
    for(int i=3;i>=0;--i){S[i]=le;le^=ranks[i];}
    int degree[20], base=0;
    for(int i=0;i<20;++i){
        U bit=1u<<i;
        adj[i]=(G[w[i]]&(bit-1))|(S[w[i]]&~((bit-1)|bit));
        degree[i]=__builtin_popcount(adj[i]);
        base+=std::max(0,degree[i]-7);
    }
    uint64_t code=0;
    for(int i=0;i<20;++i)code|=uint64_t(w[i])<<(2*i);
    unsigned good=0, cheap=0;
    for(int t=0;t<=8;++t){
        // The last t cyclic neighbours precede v in the original order.
        U L[20];
        for(int p=0;p<20;++p){
            int i=p-t;if(i<0)i+=20;
            U a=adj[i];
            L[p]=((a<<t)|(a>>(20-t)))&((1u<<p)-1);
        }
        bool bad=forcedAP(L);
        if(words<=5 || words%50021==0) assert(bad==brute(L));
        if(bad)continue;
        ++pass[t];good|=1u<<t;
        int need=base;
        for(int i=20-t;i<20;++i)if(degree[i]<=7)++need;
        if(need<=8){++budget[t];cheap|=1u<<t;}
    }
    if(good) std::fprintf(out,"%010llx %03x %03x\n",
                          (unsigned long long)code,good,cheap);
}
void dfs(int i) {
    if(i==20){leaf();return;}
    for(int r=0;r<4;++r)if(cnt[r]<5 && (!r || cnt[r]<cnt[r-1])){
        w[i]=r;++cnt[r];ranks[r]|=1u<<i;
        dfs(i+1);
        ranks[r]^=1u<<i;--cnt[r];
    }
}
int main(int argc,char **argv){
    out=std::fopen(argv[1],"w");if(!out)return 2;
    dfs(0);std::fclose(out);assert(words==1662804);
    std::printf("words %d, word/split pairs %d\n",words,words*9);
    for(int t=0;t<=8;++t)std::printf("t=%d AP-free=%d also-deficit-feasible=%d\n",t,pass[t],budget[t]);
}
"""
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if compiler:
    subprocess.run([compiler, "-O3", "-std=c++11", "-x", "c++", "-", "-o", str(work/"filter")],
                   input=src, text=True, check=True)
    subprocess.run([str(work/"filter"), str(work/"profiles.txt")], check=True)
else:
    import numpy as np
    from collections import defaultdict
    levels = {(0,0,0,0): np.zeros(1, np.uint64)}
    for i in range(20):
        nxt = defaultdict(list)
        for c, a in levels.items():
            for r in range(4):
                if c[r] == 5 or (r and c[r] >= c[r-1]):
                    continue
                key = c[:r] + (c[r]+1,) + c[r+1:]
                nxt[key].append(a | np.uint64(r << (2*i)))
        levels = {c: np.concatenate(xs) for c,xs in nxt.items()}
    codes, = levels.values()
    assert len(codes) == 1662804
    passes = np.zeros(9, np.int64)
    budgets = passes.copy()
    bits = np.array([1<<j for j in range(20)], np.uint32)
    pop = np.array([i.bit_count() for i in range(1<<10)], np.int16)
    with (work/"profiles.txt").open("w") as out:
        for start in range(0,len(codes),8192):
            a = codes[start:start+8192]
            w = ((a[:,None] >> (2*np.arange(20,dtype=np.uint64))) & 3).astype(np.uint8)
            m = np.stack([((w==r)*bits).sum(axis=1,dtype=np.uint32) for r in range(4)])
            ge = np.bitwise_or.accumulate(m[::-1])[::-1]
            le = np.bitwise_or.accumulate(m)
            ix = np.arange(len(a))
            adj = np.stack([(ge[w[:,j],ix] & (bits[j]-np.uint32(1))) |
                            (le[w[:,j],ix] & ~(bits[j]*np.uint32(2)-np.uint32(1))) for j in range(20)])
            deg = pop[adj&1023]+pop[adj>>10]
            need = np.maximum(0,deg-7).sum(axis=0)
            good = np.zeros(len(a),np.uint16)
            cheap = good.copy()
            for t in range(9):
                rot = np.roll(adj,t,axis=0)
                L = ((rot<<t)|(rot>>(20-t))) & (bits[:,None]-np.uint32(1))
                closer = np.zeros_like(L)
                closer[1:] = np.bitwise_or.accumulate(L[:-1],axis=0)
                pool = np.zeros(len(a),np.uint32)
                bad = np.zeros(len(a),bool)
                for e in reversed(range(20)):
                    b = L[e]&pool
                    least = b&(-b)
                    bad |= (b!=0)&((L[e]&closer[e]&(-(least<<1)))!=0)
                    pool |= L[e]&(L[e]-np.uint32(1))
                ok = ~bad
                fit = ok & ((need+(deg[20-t:]<=7).sum(axis=0))<=8)
                passes[t] += ok.sum()
                budgets[t] += fit.sum()
                good |= ok.astype(np.uint16)<<t
                cheap |= fit.astype(np.uint16)<<t
            for i in np.flatnonzero(good):
                print(f"{int(a[i]):010x} {int(good[i]):03x} {int(cheap[i]):03x}",file=out)
    print("words",len(codes),"word/split pairs",9*len(codes))
    for t in range(9):
        print(f"t={t} AP-free={passes[t]} also-deficit-feasible={budgets[t]}")
import hashlib
data = (work/"profiles.txt").read_bytes()
print("Distinct AP-surviving words:", data.count(b"\n"), "table SHA256:",hashlib.sha256(data).hexdigest())
```
