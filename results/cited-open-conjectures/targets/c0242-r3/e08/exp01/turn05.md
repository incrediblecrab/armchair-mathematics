```python
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import subprocess, shutil
import numpy as np

n = 8276
Z = set(range(284)) | set(range(4001,4276)) | set(range(7993,8277)) | {2069,6207}

def columns(p):
    a,r = divmod(n-3,p)
    c = [(-1)**i * comb(r,i) % p for i in range(r+1)]
    return {j*p+i:tuple((-1)**j*comb(a,j)*c[i-t]%p if 0<=i-t<=r else 0
                        for t in range(4))
            for j in range(a+1) for i in range(r+4)}

def pack(v):
    return sum(int(x)<<(16*i) for i,x in enumerate(v))

# For reflected layers the four columns are minus each other's reversal.
# Bucket half-assignments by v[0]+v[3] mod p, invariant under reversal.
# Within each bucket join each signature to the reversal of every equal mate.
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
struct E{U v; int m;};
struct Node{U v; int m,next;};
const U one=0x0001000100010001ULL, hi=one*32768;
int p; U bias;
U add(U x,U y){U s=x+y; return s-(((s+bias)&hi)>>15)*p;}
U rev(U x){return (x<<48)|((x&0xffff0000ULL)<<16)|
                          ((x>>16)&0xffff0000ULL)|(x>>48);}
U hashv(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;
             x*=0x94d049bb133111ebULL;return x^(x>>31);}
vector<vector<E>> groups(const vector<U>& c,int l,int r){
    vector<U> sums(1u<<(r-l));
    for(int j=l;j<r;j++){
        int h=1<<(j-l);
        for(int i=0;i<h;i++) sums[h+i]=add(sums[i],c[j]);
    }
    vector<vector<E>> g(p);
    for(int m=0;m<int(sums.size());m++){
        U x=sums[m];g[((x&65535)+(x>>48))%p].push_back({x,m<<l});
    }
    return g;
}
int main(){
    int h; cin>>p>>h; bias=(32768-p)*one;
    if(h>30) return 2;
    vector<U> c(h);for(auto& x:c)cin>>x;
    auto A=groups(c,0,h/2), B=groups(c,h/2,h);
    size_t sz=16;while(sz<(U(1)<<h)*2/p)sz*=2;
    vector<int> heads(sz); vector<Node> nodes;
    U seen=0;
    for(int b=0;b<p;b++){
        fill(heads.begin(),heads.end(),-1);nodes.clear();
        for(int i=0;i<p;i++){
            int j=b-i;if(j<0)j+=p;
            for(E a:A[i]) for(E d:B[j]){
                U x=add(a.v,d.v), y=rev(x);int m=a.m|d.m;
                int s=hashv(y)&(sz-1);
                for(int k=heads[s];k>=0;k=nodes[k].next) if(nodes[k].v==y){
                    cout<<m<<' '<<nodes[k].m<<'\n'<<nodes[k].m<<' '<<m<<'\n';
                }
                if(x==y)cout<<m<<' '<<m<<'\n';
                s=hashv(x)&(sz-1);int k=nodes.size();
                nodes.push_back({x,m,heads[s]});heads[s]=k;
            }
        }
        seen+=nodes.size();
    }
    return seen==(U(1)<<h)?0:3;
}
'''
p = 3989
C = columns(p)
K = sorted(k for k in C if k not in Z and 2*k<n)
assert {n-k for k in K}|set(K)==C.keys()-Z
assert all(C[n-k]==tuple(-v%p for v in reversed(C[k])) for k in K)
with TemporaryDirectory() as td:
    src,exe = Path(td)/"pairs.cpp",Path(td)/"pairs"
    src.write_text(cpp)
    subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
    data = f"{p} {len(K)}\n"+" ".join(str(pack(C[k])) for k in K)
    output = subprocess.run([str(exe)],input=data,text=True,capture_output=True,check=True,timeout=210).stdout
pairs = [tuple(map(int,line.split())) for line in output.splitlines()]
assert len(pairs)==len(set(pairs))
def ones(l,r):
    return {k for i,k in enumerate(K) if l>>i&1}|{n-k for i,k in enumerate(K) if r>>i&1}
states = [ones(l,r) for l,r in pairs]
assert all(all(sum(C[k][t] for k in s)%p==0 for t in range(4)) for s in states)
print("3989: free layers, lifts, reflection-fixed lifts:",2*len(K),len(states),sum(l==r for l,r in pairs),flush=True)

q = 7963
Q = columns(q)
assigned = Z | C.keys()
free = sorted(Q.keys()-assigned)
h = len(free)//2
rep = sum(1<<(16*j) for j in range(4))
hi,bias = np.uint64(32768*rep),np.uint64((32768-q)*rep)
def add(x,y):
    s=x+y
    return s-(((s+bias)&hi)>>np.uint64(15))*np.uint64(q)
def sums(cols):
    v=np.empty(1<<len(cols),dtype=np.uint64)
    v[0]=0
    for i,c in enumerate(cols):
        b=1<<i
        v[b:2*b]=add(v[:b],np.uint64(pack(c)))
    return v
L = sums([Q[k] for k in free[:h]])
order = L.argsort()
L = L[order]
R = sums([tuple(-x%q for x in Q[k]) for k in free[h:]])
targets = {}
for i,s in enumerate(states):
    tgt = tuple(-sum(Q[k][t] for k in s if k in Q)%q for t in range(4))
    targets.setdefault(tgt,[]).append(i)
joined = []
for tgt,idx in targets.items():
    rr=add(R,np.uint64(pack(tgt)))
    lo=L.searchsorted(rr)
    ok=np.flatnonzero((lo<len(L)) & (L[np.minimum(lo,len(L)-1)]==rr))
    for j in ok:
        for l in order[lo[j]:L.searchsorted(rr[j],side="right")]:
            m=int(l)|(int(j)<<h)
            ext={k for z,k in enumerate(free) if m>>z&1}
            for i in idx:
                s=states[i]|ext
                assert all(sum(Q[k][t] for k in s if k in Q)%q==0 for t in range(4))
                joined.append(s)
print("7963: additional free layers, distinct targets, joint lifts:",len(free),len(targets),len(joined))
print("joint support-size histogram:",dict(Counter(map(len,joined))))
if len(joined)<=16:
    print("occupied layers in each joint lift:",[sorted(s) for s in joined])
```
