```python
from itertools import product
from pathlib import Path
import tempfile, subprocess, shutil
import numpy as np

def canon(w):
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in w)

allw = list(product(range(4), repeat=5))
W = [w for w in allw if w == canon(w)]
P = [w for w in W if len(set(w)) == 3 and all(w[i-1] != w[i] for i in range(5))]
profiles = [(w,0) for w in W] + [(w,t) for w in P for t in (1,2)]
idx = {p:i for i,p in enumerate(profiles)}
ids = [[idx.get((canon(w),t),-1) for t in range(3)] for w in allw]

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

actions = []
for k,d in product(range(5),(1,-1)):
    perm = [1 << idx[canon(tuple(w[(k+d*i)%5] for i in range(5))),t] for w,t in profiles]
    actions.append((k,d,perm))

def cap(M):
    ans = 0
    for w in W:
        n = len(set(w))
        if n < 3:
            continue
        for h in range(4):
            seen = [{w[i-1],w[(i+1)%5],h} for i in range(5)]
            for i in bits(M):
                j = (i+1)%5
                extra = set(range(4)) - {w[i],w[j],h}
                if len(extra) != 1:
                    break
                seen[i] |= extra
                seen[j] |= extra
            else:
                if all(len(a)>=3 for a in seen):
                    ans |= 1 << idx[w,0]
                if w in P:
                    ans |= 1 << idx[w,2]
                    missing, = set(range(4)) - set(w)
                    if all(len(a)>=3 or missing in a for a in seen):
                        ans |= 1 << idx[w,1]
    return ans

# Keep an actual construction for every retained minimal set.
live = {}
def insert(s, path, orbit):
    if any((f & s) == f for f in live):
        return
    for k,d,perm in actions if orbit else actions[:1]:
        t = sum(perm[i] for i in bits(s))
        if t in live:
            continue
        for f in list(live):
            if (t & f) == t:
                del live[f]
        live[t] = path + ((k,d),) if orbit else path

for M in range(32):
    insert(cap(M), (("cap",M),), False)
print("minimal cap sets",len(live),flush=True)
assert len(live)==17

shapes = [k for k in product(range(5),repeat=5) if sum(k)==5 and
          k == min(k[i:]+k[:i] for i in range(5))]
assert len(shapes)==25
# Face order for marking bits: at a_i, first the k_i advancing outer
# edges, then (a_i,a_{i+1},b_s) at the advanced offset.
cpp = r'''
#include <cstdio>
#include <cstdint>
#include <cstring>
using U = uint64_t;
int col[1024][5], id[1024][3], rep[51], spare[1024], triples[10][3];
U tab[61][1024];
int main(){
    for(int w=0;w<1024;w++){
        int z=w, used=0;
        for(int i=4;i>=0;i--){col[w][i]=z%4;used|=1<<(z%4);z/=4;}
        spare[w]=15^used;
        for(int t=0;t<3;t++) if(scanf("%d",&id[w][t])!=1)return 1;
    }
    for(int i=0;i<51;i++)if(scanf("%d",rep+i)!=1)return 2;
    int k[5];
    while(scanf("%d%d%d%d%d",k,k+1,k+2,k+3,k+4)==5){
        int n=0,s=0,adj[10]={},touch[1024]={};
        auto face=[&](int a,int b,int c){
            triples[n][0]=a;triples[n][1]=b;triples[n][2]=c;
            touch[1<<n]=(1<<a)|(1<<b)|(1<<c);n++;
            adj[a]|=(1<<b)|(1<<c);adj[b]|=(1<<a)|(1<<c);adj[c]|=(1<<a)|(1<<b);
        };
        for(int i=0;i<5;i++){
            for(int j=0;j<k[i];j++){face(i,5+s,5+(s+1)%5);s=(s+1)%5;}
            face(i,(i+1)%5,5+s);
        }
        for(int m=1;m<1024;m++)touch[m]=touch[m&-m]|touch[m&(m-1)];
        memset(tab,0,sizeof tab);
        for(int v=0;v<51;v++)for(int b=0;b<1024;b++){
            int a=rep[v],c[10],seen[10]={},R=0;
            for(int i=0;i<5;i++){c[i]=1<<col[a][i];c[i+5]=1<<col[b][i];}
            for(int i=0;i<10;i++){
                for(int m=adj[i];m;m&=m-1)seen[i]|=c[__builtin_ctz(m)];
                int *q=triples[i];
                if(__builtin_popcount(c[q[0]]|c[q[1]]|c[q[2]])==3)R|=1<<i;
            }
            int A[3]={},B[3]={};
            for(int i=0;i<5;i++){
                if(__builtin_popcount(seen[i])<3)A[2]|=1<<i;
                if(__builtin_popcount(seen[i]|spare[a])<3)A[1]|=1<<i;
                if(__builtin_popcount(seen[5+i])<3){
                    B[0]|=1<<(5+i);
                    if(!(seen[5+i]&spare[b]))B[1]|=1<<(5+i);
                }
            }
            for(int m=R;;m=(m-1)&R){
                int untouched=1023^touch[m]; U out=0;
                for(int t=0;t<3;t++)if(id[b][t]>=0 && !(B[t]&untouched))out|=U(1)<<id[b][t];
                for(int t=0;t<3;t++)if(id[a][t]>=0 && !(A[t]&untouched))tab[id[a][t]][m]|=out;
                if(!m)break;
            }
        }
        if(fwrite(tab,sizeof tab,1,stdout)!=1)return 3;
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    src,exe = Path(td)/"transfer.cpp",Path(td)/"transfer"
    src.write_text(cpp)
    subprocess.run([shutil.which("c++") or "g++","-std=c++11","-O3",str(src),"-o",str(exe)],check=True)
    data = [*ids,[allw.index(w) for w in W],*shapes]
    inp = "\n".join(" ".join(map(str,row)) for row in data).encode()
    buf = subprocess.run([str(exe)],input=inp,stdout=subprocess.PIPE,check=True).stdout
T = np.frombuffer(buf,np.uint64).reshape(25,61,1024)

targets = [int(x,16) for x in ("1d78780280002f00","1d78078001fc0000")]
for depth in (1,2):
    parents = sorted(live.items())
    for k,tab in zip(shapes,T):
        for f,path in parents:
            images = np.bitwise_or.reduce(tab[list(bits(f))],axis=0)
            unique, marks = np.unique(images,return_index=True)
            for s,m in zip(unique,marks):
                insert(int(s),path+(("sleeve",k,int(m)),),True)
    print("depth",depth,"minimal sets",len(live),"target hits",[s in live for s in targets],flush=True)

for s in targets:
    print("exact abstract target",f"{s:016x}","concrete child",live.get(s))
print("Orientation (k,d) means new outer vertex i is old outer vertex (k+d*i) modulo 5.")
```
