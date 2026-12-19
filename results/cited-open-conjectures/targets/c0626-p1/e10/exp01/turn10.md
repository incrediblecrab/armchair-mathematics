```python
import itertools as it
import shutil
import subprocess
import tempfile
from pathlib import Path
import numpy as np

# Mark eight singletons in one quotient fiber and translate their horizontal
# coordinates to sum zero. This preserves all tests using 3, 6, 9, ... of
# that fiber. Every pair sum of the eight must then be a hole of layer 9.
# Also test every possible ninth point, without requiring the nine to sum zero.
src = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
constexpr int Q=729,L=(Q+63)/64;
struct Bits { uint64_t w[L]{}; };
static int ad[Q][Q],ng[Q],X[10],first8[8],first9[9];
static Bits pairs[Q],trip[Q],six[Q],nine[Q];
static unsigned long long nodes,h8,h9;
static bool done;
inline bool has(const Bits& b,int x){return (b.w[x/64]>>(x%64))&1;}
inline void put(Bits& b,int x){b.w[x/64]|=1ULL<<(x%64);}
inline void del(Bits& b,int x){b.w[x/64]&=~(1ULL<<(x%64));}
inline void meet(Bits& a,const Bits& b){for(int k=0;k<L;k++)a.w[k]&=b.w[k];}
inline bool empty(const Bits& a){for(auto t:a.w)if(t)return false;return true;}
inline int pop(Bits& a){
    for(int k=0;k<L;k++)if(a.w[k]){
        int j=__builtin_ctzll(a.w[k]);a.w[k]&=a.w[k]-1;return 64*k+j;
    }return -1;
}
void extend9(){
    // The ninth plus all eight has sum equal to the ninth.
    Bits A=nine[0];
    for(int i=0;i<8;i++)del(A,X[i]);
    for(int i=0;i<8;i++)for(int j=0;j<i;j++){
        meet(A,trip[ad[X[i]][X[j]]]);if(empty(A))return;
    }
    // Complement of a five-subset in the marked eight is a triple.
    for(int i=0;i<8;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
        int s=ad[ad[X[i]][X[j]]][X[k]];
        meet(A,six[ng[s]]);if(empty(A))return;
    }
    int z=pop(A);
    if(z>=0){
        X[8]=z;std::copy(X,X+9,first9);++h9;
    }
}
void search(Bits A,int n,int s){
    if(++nodes>20000000){done=false;return;}
    if(n==6){
        int x;
        while((x=pop(A))>=0){
            int y=ng[ad[s][x]];
            if(y<=x||!has(A,y)||!has(pairs[x],y))continue;
            bool ok=true;
            for(int j=0;j<n;j++)if(!has(trip[ad[x][X[j]]],y)){ok=false;break;}
            if(!ok)continue;
            X[6]=x;X[7]=y;
            if(!h8)std::copy(X,X+8,first8);
            ++h8;extend9();if(h9)return;
        }return;
    }
    int x;
    while(done&&!h9&&(x=pop(A))>=0){
        Bits B=A;meet(B,pairs[x]);
        for(int j=0;j<n;j++)meet(B,trip[ad[x][X[j]]]);
        int left=0;for(auto t:B.w)left+=__builtin_popcountll(t);
        if(left<7-n)continue;
        X[n]=x;search(B,n+1,ad[s][x]);
    }
}
int main(){
    for(int x=0;x<Q;x++)for(int y=0;y<Q;y++){
        int a=x,b=y,s=0;
        for(int p=1;p<Q;p*=3){s+=(a%3+b%3)%3*p;a/=3;b/=3;}
        ad[x][y]=s;
    }
    for(int x=0;x<Q;x++)ng[x]=ad[x][x];
    int e;
    while(scanf("%d",&e)==1){
        int H[3][Q],root[Q];
        for(auto& row:H)for(auto& x:row)if(scanf("%d",&x)!=1)return 2;
        for(auto& x:root)if(scanf("%d",&x)!=1)return 2;
        Bits all;
        for(int x=0;x<Q;x++){
            put(all,x);pairs[x]={};trip[x]={};six[x]={};nine[x]={};
            for(int y=0;y<Q;y++){
                int a=ad[x][y],b=ng[a];
                if(H[1][a])put(pairs[x],y);
                if(a && H[0][b])put(trip[x],y);
                if(H[1][b])put(six[x],y);
                if(H[2][b])put(nine[x],y);
            }
        }
        nodes=h8=h9=0;done=true;
        for(int x=0;x<Q && done && !h9;x++){
            del(all,x);if(!root[x])continue;
            Bits B=all;meet(B,pairs[x]);X[0]=x;search(B,1,x);
        }
        printf("extra=%d exhaustive=%d nodes=%llu marked8=%llu found9=%llu",
               e,int(done&&!h9),nodes,h8,h9);
        if(h8){printf(" eight=");for(int j=0;j<8;j++)printf("%d,",first8[j]);}
        if(h9){printf(" nine=");for(int j=0;j<9;j++)printf("%d,",first9[j]);}
        puts("");fflush(stdout);
    }
}
'''
p=3**np.arange(6)
V=(np.arange(729)[:,None]//p%3).astype(np.int16)
occ=np.array(list(it.product(range(3),repeat=8)),dtype=np.int16)
sz=occ.sum(1)
B=list(map(int,p)) + [0]
perms=np.array(list(it.permutations(range(8))),dtype=np.int16)
inputs=[]; table={}
for e in (0,4,13,41,80,121,368):
    U=V[B+[e]]
    s=(occ@U%3)@p
    counts=np.zeros((17,729),dtype=np.int64)
    np.add.at(counts,(sz,s),2**(occ==1).sum(1))
    table[e]=counts
    # In a lexicographically minimal image of a normalized marked eight,
    # its least point is least in its orbit under these linear parts.
    # An affine core automorphism contributes no translation to 3k-sums.
    A=(U[perms[:,:6]]-U[perms[:,6],None,:])%3
    good=np.all(((V[e]@A+U[perms[:,6]])%3)==U[perms[:,7]],axis=1)
    A=np.unique(A[good],axis=0)
    root=np.ones(729,dtype=bool)
    for a in A:
        root &= np.arange(729)<=((V@a%3)@p)
    print("extra",e,"core linear symmetries",len(A),"root representatives",int(root.sum()),flush=True)
    inputs.append(" ".join(map(str,[e,*((counts[[12,9,6]]==0).astype(int).ravel()),*root.astype(int)])))
cc=shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as td:
    path=Path(td)/"fiber.cpp"; exe=Path(td)/"fiber"
    path.write_text(src)
    subprocess.run([cc,"-O3","-std=c++17",str(path),"-o",str(exe)],check=True)
    proc=subprocess.Popen([str(exe)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    proc.stdin.write("\n".join(inputs)+"\n");proc.stdin.close()
    bounds={}
    for line in proc.stdout:
        print(line.rstrip(),flush=True)
        a=dict(z.split("=",1) for z in line.split())
        e=int(a["extra"])
        for key in ("eight","nine"):
            if key not in a:continue
            X=[int(x) for x in a[key].strip(",").split(",")]
            assert len(set(X))==len(X) and not np.any(V[X[:8]].sum(0)%3)
            for j in range(3,len(X)+1,3):
                g=((-V[np.array(list(it.combinations(X,j)))].sum(1))%3)@p
                assert table[e][15-j,g].sum()==0
                if j==3:assert np.all(g!=0)
        if int(a["exhaustive"]):
            bounds[e]=8 if int(a["marked8"]) else 7
    assert proc.wait()==0
profiles=[(a,b,14-a-b) for a in range(15) for b in range(15-a)
          if b<=14-a-b and (b+2*(14-a-b))%3==0]
print("certified dimension-six fiber-size upper bounds",bounds)
print("core/profile cases excluded",sum(max(m)>k for k in bounds.values() for m in profiles))
```
