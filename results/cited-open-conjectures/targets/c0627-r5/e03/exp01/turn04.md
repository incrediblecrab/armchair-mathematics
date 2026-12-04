```python
import itertools
import shutil
import subprocess
import tempfile
from pathlib import Path

# Adversarial split relaxation: allow A to be ANY 64 indices, even before
# checking its sum. A high-only witness W with t fully selected triples
# costs at most 32+t removals from a zero-sum A: for each high type,
# min(a,w) >= 2*a/3 - max(2-w,0), and sum max(2-w,0) = 8+t.
# Compute guaranteed attainable lengths by block density and triple budget.
src = r'''
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
using namespace std;
using U = uint64_t;
constexpr int K=6;
struct D { U p[K+1][64]{}; };
U guaranteed[6][21][K+1];
int pred[4][4][64];
void dfs(int bucket,int tag,int h,const D& d,int n) {
    if(tag==4) {
        D e;
        for(int k=0;k<=K;k++)
            for(int j=0;j<16;j++) e.p[k][j]=d.p[k][4*j];
        if(bucket+1==n) {
            for(int k=0;k<=K;k++) guaranteed[n][h][k]&=e.p[k][0];
        } else dfs(bucket+1,0,h,e,n);
        return;
    }
    dfs(bucket,tag+1,h,d,n);
    D e;
    for(int k=0;k<=K;k++) for(int s=0;s<64;s++) {
        U v=d.p[k][s] | (d.p[k][pred[tag][1][s]]<<1)
            | (d.p[k][pred[tag][2][s]]<<2);
        // K is the unrestricted channel; k<K counts fully used triples.
        if(k) v |= d.p[k==K?K:k-1][pred[tag][3][s]]<<3;
        e.p[k][s]=v;
    }
    dfs(bucket,tag+1,h+1,e,n);
}
int main(){
    for(int t=0;t<4;t++) for(int m=0;m<4;m++) for(int s=0;s<64;s++){
        int z=0;
        for(int i=0;i<3;i++)
            z|=((((s>>(2*i))&3)-m*(((4+t)>>(2-i))&1)+4)&3)<<(2*i);
        pred[t][m][s]=z;
    }
    for(int n=1;n<=5;n++){
        D d;
        for(int k=0;k<=K;k++) d.p[k][0]=1;
        for(int h=0;h<=4*n;h++) for(int k=0;k<=K;k++)
            guaranteed[n][h][k]=~U(0);
        dfs(0,0,0,d,n);
        for(int h=0;h<=4*n;h++) {
            cout<<n<<" "<<h;
            for(int k=0;k<=K;k++) cout<<" "<<guaranteed[n][h][k];
            cout<<"\n";
        }
    }
}
'''
with tempfile.TemporaryDirectory() as tmp:
    f = Path(tmp)/"blocks.cc"
    exe = Path(tmp)/"blocks"
    f.write_text(src)
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc, "native compiler unavailable"
    subprocess.run([cc,"-std=c++17","-O3",str(f),"-o",str(exe)],check=True)
    records = subprocess.check_output([str(exe)],text=True,timeout=185)
G = {}
for row in records.splitlines():
    n,h,*layers = map(int,row.split())
    G[n,h] = layers
    assert all(x & 1 for x in layers)
    assert all(x & ~y == 0 for x,y in zip(layers,layers[1:]))

def product(a,b):
    z=0
    while a:
        t=a & -a
        z |= b << (t.bit_length()-1)
        a -= t
    return z

def profiles(parts,h=38):
    if not parts:
        if h==0: yield ()
        return
    for i in range(max(0,h-4*sum(parts[1:])),min(h,4*parts[0])+1):
        for rest in profiles(parts[1:],h-i):
            yield (i,)+rest

def minimum_budget(blocks):
    # For the unrestricted local channel use its rigorous cost upper bound
    # min(h,floor(l/3)), not a fictitious cost of six.
    dp=[0]+[100]*68
    for n,h in blocks:
        local=[100]*min(3*h+1,69)
        for l in range(len(local)):
            if (G[n,h][-1]>>l)&1:
                local[l]=next((k for k in range(6) if (G[n,h][k]>>l)&1),
                              min(h,l//3))
        nd=[100]*69
        for l,c in enumerate(local):
            if c==100: continue
            for i,v in enumerate(dp[:69-l]):
                if v+c<nd[i+l]: nd[i+l]=v+c
        dp=nd
    return dp[68]

for parts in ((5,5,5),(5,5,4,1),(5,5,3,2),(5,4,4,2),(4,4,4,3)):
    hist={}
    misses=[]
    bestcase=None
    for hs in profiles(parts):
        if hs[0]==4*parts[0]: continue  # lowest bucket lacks high mask 4
        blocks=list(zip(parts,hs))
        poly=1
        for key in blocks: poly=product(poly,G[key][-1])
        if not (poly>>68)&1:
            misses.append(hs)
            continue
        t=minimum_budget(blocks)
        assert t<100
        cutoff=min(51,32+t)
        hist[cutoff]=hist.get(cutoff,0)+1
        if bestcase is None or cutoff<bestcase[0]: bestcase=(cutoff,hs)
    print("bucket partition",parts,"certified removal cutoffs / density-profile counts",
          sorted(hist.items()),"uncertified profiles",len(misses),
          "first misses",misses[:12],"strongest",bestcase,flush=True)
```
