```python
from itertools import permutations, combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil
import numpy as np

# Seek a second, smaller order-exclusion certificate for the same 13 hosts.
# For two intersecting red cliques, color their difference, intersection,
# and reverse difference 0,1,2. Every edge except 0--2 is guaranteed red.
# Enumerate avoiding local words by single deletions, without path-length DP.
source = r"""
#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <unordered_set>
using namespace std;
using U=uint64_t;
U masks[10][11][10], counts[10][11][10];
int idx[27];
bool red(int x,int y){return !((x==0&&y==2)||(x==2&&y==0));}
bool direct(const int *w){
    for(int flip=0;flip<2;flip++){
        bool ok=true;
        for(int k=0;k<10;k++){
            int i=k%2?10-k/2:k/2;
            int j=(k+1)%2?10-(k+1)/2:(k+1)/2;
            if(!red(w[flip?10-i:i],w[flip?10-j:j])){ok=false;break;}
        }
        if(ok)return true;
    }
    return false;
}
int encounter(const int *a,int n,bool rev){
    int seen=0,id=0;
    for(int i=0;i<n&&seen!=7;i++){
        int x=a[rev?n-i-1:i];
        if(!(seen&(1<<x))){seen|=1<<x;id=3*id+x;}
    }
    return idx[id];
}
int main(){
    array<int,3> perm{0,1,2};int num=0;
    do{idx[perm[0]*9+perm[1]*3+perm[2]]=num++;}
    while(next_permutation(perm.begin(),perm.end()));
    unordered_set<U> prev{0};
    for(int n=1;n<=19;n++){
        unordered_set<U> curr;
        for(U p:prev){
            int a[20],c[3]={};U temp=p;
            for(int j=n-2;j>=0;j--){a[j]=temp&3;temp>>=2;c[a[j]]++;}
            for(int t=0;t<3;t++){
                a[n-1]=t; c[t]++;
                U u=(p<<2)|t;
                bool ok=c[0]<=9&&c[2]<=9&&c[0]+c[1]<=10&&c[2]+c[1]<=10;
                if(ok&&n==11)ok=!direct(a);
                if(ok&&n>11){
                    for(int j=1;j<n;j++){
                        if(a[n-1-j]==a[n-j])continue;
                        int k=2*j;
                        U deleted=((u>>(k+2))<<k)|(u&((U(1)<<k)-1));
                        if(prev.find(deleted)==prev.end()){ok=false;break;}
                    }
                }
                if(ok){
                    curr.insert(u);
                    if(c[0]&&c[1]&&c[2]){
                        int f=encounter(a,n,false),l=encounter(a,n,true);
                        masks[c[0]][c[1]][c[2]]|=U(1)<<(6*f+l);
                        counts[c[0]][c[1]][c[2]]++;
                    }
                }
                c[t]--;
            }
        }
        prev.swap(curr);
    }
    for(int x=1;x<10;x++)for(int y=1;x+y<=10;y++)
        for(int z=1;z+y<=10;z++)
            printf("%d %d %d %llu %llu\n",x,y,z,
                   (unsigned long long)masks[x][y][z],(unsigned long long)counts[x][y][z]);
}
"""
with TemporaryDirectory() as td:
    src=Path(td)/"local.cpp"; exe=Path(td)/"local"
    src.write_text(source)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
    lines=subprocess.check_output([str(exe)],text=True).splitlines()
table={}
for line in lines:
    a,b,c,m,n=map(int,line.split())
    table[a,b,c]=(m,n)
assert table[5,5,5][1]==3006
print("local table: size triples",len(table),"balanced word count",table[5,5,5][1],flush=True)

q1=(70,25,137,38,162,88,161,84)
q2=(98,133,26,100,164,25,137,82)
hosts=[((18,5,10,20,9),(5,5,5,5,5))]
hosts.extend((q1,(4,5,1,6-i,i,4,4,1)) for i in range(1,6))
hosts.append((q1,(4,4,2,4,2,4,4,1)))
hosts.extend((q2,(4,5,5,5-i,i,5-j,j,1)) for i,j in [(1,1),(1,2),(2,1),(2,2),(3,1)])
hosts.append(((76,196,19,145,44,208,35,42),(3,2,4,2,5,4,4,1)))
assert len(hosts)==13

# A global order and its reverse each induce a permutation of the twin
# classes by first occurrence. Test every pair of such permutations.
cache={}
def assets(k):
    if k not in cache:
        p=np.array(list(permutations(range(k))),dtype=np.uint8)
        pos=np.argsort(p,axis=1).astype(np.uint8)
        mn={s:np.min(pos[:,[i for i in range(k) if s>>i&1]],axis=1) for s in range(1,1<<k)}
        cache[k]=(len(p),mn,{})
    return cache[k]

def projected(k,t):
    N,mn,saved=assets(k)
    if t not in saved:
        P=list(permutations(range(3)))
        f=np.empty(N,dtype=np.uint8)
        v=[mn[s] for s in t]
        for j,(a,b,c) in enumerate(P):
            f[(v[a]<v[b])&(v[b]<v[c])]=j
        bit=tuple(int.from_bytes(np.packbits(f==j,bitorder="little").tobytes(),"little") for j in range(6))
        saved[t]=f,bit
    return saved[t]

for gi,(rows,w) in enumerate(hosts):
    k=len(w); N=assets(k)[0]
    weight=[sum(w[i] for i in range(k) if s>>i&1) for s in range(1<<k)]
    cliques=[s for s in range(1,1<<k) if not any((s>>i&1) and s&rows[i] for i in range(k))]
    rules=[]
    for a,b in combinations(cliques,2):
        t=(a&~b,a&b,b&~a)
        if not all(t) or weight[a|b]<11:continue
        sizes=tuple(weight[s] for s in t)
        m,_=table[sizes]
        if m==(1<<36)-1:continue
        f,bit=projected(k,t)
        allowed=[sum(bit[l] for l in range(6) if m>>(6*j+l)&1) for j in range(6)]
        rules.append((m.bit_count(),f,allowed))
    rules.sort(key=lambda r:r[0])
    full=(1<<N)-1
    total=0; surviving_f=0
    for i in range(N):
        choices=full
        for _,f,al in rules:
            choices &= al[f[i]]
            if not choices:break
        if choices:
            total+=choices.bit_count(); surviving_f+=1
    print("host",gi,"local constraints",len(rules),"surviving first orders",surviving_f,
          "compatible first/last pairs",total,"of",N*N,flush=True)
```
