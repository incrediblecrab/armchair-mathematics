```python
import itertools as it
import math
import shutil
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

import networkx as nx
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

# Reproduce the complete eight-terminal exception list without retaining
# the K8 layer. Then test proper restrictions of the exceptions themselves:
# fractional feasibility on K8 does not establish an unscaled coloring.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using I=uint32_t;
int K,M,B,g,L[8][8],nm,maskv[35],splitv[35],bad[35],ord[8],hist[8];
int eu[28],ev[28]; U best,full,compat[5][35]; bool last;
long long counts[9],nonint;
vector<I> triang;
bool color(int used,int sp,array<U,8> d){
    if(used==255)return true;
    int v=-1,sz=99;
    for(int u=0;u<8;u++)if(!(used>>u&1)){
        int b=__builtin_popcountll(d[u]);if(b<sz){v=u;sz=b;}
    }
    U a=d[v];
    while(a){
        int z=__builtin_ctzll(a);a&=a-1;
        if(bad[z]&~sp)continue;
        auto f=d;bool ok=true;
        for(int u=0;u<8;u++)if(u!=v && !(used>>u&1)){
            f[u]&=compat[L[v][u]][z];
            if(!f[u]){ok=false;break;}
        }
        if(ok && color(used|(1<<v),sp|splitv[z],f))return true;
    }
    return false;
}
bool colored(){array<U,8> d;d.fill(full);return color(0,0,d);}
array<long long,5> levels;
vector<I> deep;
void deletions(int j,int depth,I missing){
    ++levels[depth];
    if(depth==4){deep.push_back(missing);return;}
    for(int e=j;e<28;e++){
        int a=eu[e],b=ev[e],p=L[a][b];
        L[a][b]=L[b][a]=0;
        if(!colored())deletions(e+1,depth+1,missing|(I(1)<<e));
        L[a][b]=L[b][a]=p;
    }
}
void exception(){
    ++nonint;
    cout<<"EX "<<K<<" ";
    for(int e=0;e<28;e++)cout<<L[eu[e]][ev[e]];
    levels={};deep.clear();deletions(0,0,0);
    cout<<" uncolorable_after_0_to_4_deletions";
    for(auto a:levels)cout<<" "<<a;
    long long remain=0,pbad=0;
    // A bad triangulation would have to remain bad after deleting ANY
    // four of its missing edges. The first four already give a cheap filter.
    if(!deep.empty()){
        unordered_set<I> hard(deep.begin(),deep.end());
        for(I present:triang){
            I miss=((I(1)<<28)-1)^present,four=0;
            for(int j=0;j<4;j++){I b=miss&-miss;four|=b;miss-=b;}
            if(!hard.count(four))continue;
            ++remain;
            int save[28];
            for(int e=0;e<28;e++){
                int a=eu[e],b=ev[e];save[e]=L[a][b];
                if(!(present>>e&1))L[a][b]=L[b][a]=0;
            }
            if(!colored())++pbad;
            for(int e=0;e<28;e++)L[eu[e]][ev[e]]=L[ev[e]][eu[e]]=save[e];
        }
    }
    cout<<" triangulations_needing_test "<<remain<<" planar_failures "<<pbad<<endl;
}
void canon(int n,int pos,U key){
    if(pos==n){
        if(key<best){best=key;last=false;}
        if(key==best && ord[n-1]==n-1)last=true;
        return;
    }
    int z=pos+1;while(z<n && hist[ord[z]]==hist[ord[pos]])++z;
    do{
        U v=key;
        for(int j=pos;j<z;j++)for(int i=0;i<j;i++)
            v=(v<<2)|(L[ord[i]][ord[j]]-1);
        if((v<<(n*(n-1)-z*(z-1)))<=best)canon(n,z,v);
    }while(next_permutation(ord+pos,ord+z));
}
void extend(int n,int j,unordered_set<U>& siblings);
void augment(int n,unordered_set<U>& siblings){
    for(int i=0;i<n;i++){
        hist[i]=0;ord[i]=i;
        for(int j=0;j<n;j++)if(i!=j)hist[i]+=1<<(3*(L[i][j]-1));
    }
    if(hist[n-1]!=*max_element(hist,hist+n))return;
    sort(ord,ord+n,[](int a,int b){return hist[a]!=hist[b]?hist[a]<hist[b]:a<b;});
    best=~U(0);last=false;canon(n,0,0);
    if(!last || !siblings.insert(best).second)return;
    ++counts[n];
    if(n==8){if(!colored())exception();return;}
    unordered_set<U> children;extend(n,0,children);
}
void extend(int n,int j,unordered_set<U>& siblings){
    if(j==n){augment(n+1,siblings);return;}
    int lo=1,hi=B;
    for(int i=0;i<j;i++){
        int a=L[n][i],b=L[j][i];lo=max(lo,abs(a-b));hi=min({hi,a+b,g-a-b});
    }
    for(int p=lo;p<=hi;p++){L[n][j]=L[j][n]=p;extend(n,j+1,siblings);}
}
int main(int argc,char**argv){
    K=atoi(argv[1]);M=2*K+1;B=K+1;g=M+2;
    int j=0;for(int a=0;a<8;a++)for(int b=a+1;b<8;b++){eu[j]=a;ev[j++]=b;}
    int ng;cin>>ng;unordered_set<I> unique;
    while(ng--){
        I v;cin>>v;array<int,8> p={0,1,2,3,4,5,6,7};
        do{
            I w=0;
            for(int e=0;e<28;e++)if(v>>e&1){
                int a=p[eu[e]],b=p[ev[e]];if(a>b)swap(a,b);
                w|=I(1)<<(a*(15-a)/2+b-a-1);
            }
            unique.insert(w);
        }while(next_permutation(p.begin(),p.end()));
    }
    triang.assign(unique.begin(),unique.end());
    for(int z=0;z<(1<<M);z++)if(__builtin_popcount((unsigned)z)==K)maskv[nm++]=z;
    full=(U(1)<<nm)-1;
    for(int i=0;i<nm;i++){
        int a=maskv[i],h=0;
        for(int u=0;u<M;u++)for(int v=u+1;v<M;v++,h++){
            if(((a>>u)^(a>>v))&1)splitv[i]|=1<<h;
            if(!(a>>u&1)&&(a>>v&1))bad[i]|=1<<h;
        }
        compat[0][i]=full;
        for(int j=0;j<nm;j++){
            int d=__builtin_popcount((unsigned)(a^maskv[j]))/2;
            for(int p=1;p<=B;p++)if(p-1<=d&&d<=p)compat[p][i]|=U(1)<<j;
        }
    }
    unordered_set<U> root;augment(1,root);
    cout<<"SUMMARY k="<<K<<" K8_classes="<<counts[8]<<" complete_integral_failures="<<nonint
        <<" distinct_labeled_triangulations="<<triang.size()<<endl;
}
'''

g6 = [b"G~vMMC",b"G^vMNC",b"Gz~MMC",b"G~V]MC",b"GNvMNc",b"Gz^mMC",
      b"Gzn]MC",b"Gz}M]C",b"Gz~KMK",b"G~U]]C",b"GNtM^c",b"GL~MNc",
      b"GNuM^c",b"G~UU}C"]
edges = list(it.combinations(range(8),2))
gs = [nx.from_graph6_bytes(s) for s in g6]
assert all(len(G)==8 and G.number_of_edges()==18 and nx.check_planarity(G)[0] for G in gs)
assert not any(nx.is_isomorphic(G,H) for G,H in it.combinations(gs,2))
data = " ".join(map(str,[len(gs)]+[sum(1<<edges.index(tuple(sorted(e))) for e in G.edges)
                                      for G in gs]))
exceptions=[]
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"restr.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-O3","-std=c++17",
                    str(p/"restr.cpp"),"-o",str(p/"restr")],check=True)
    for k in (2,3):
        s=subprocess.run([str(p/"restr"),str(k)],input=data,text=True,
                         check=True,capture_output=True).stdout
        print(s,end="",flush=True)
        exceptions.extend((k,t.split()[2]) for t in s.splitlines() if t.startswith("EX "))

# Try a particularly simple exact coloring for the complete exceptions:
# use two copies of the target palette. Numerical solutions count only
# after all 37 mask-mass constraints have been checked with integer arithmetic.
V=((np.arange(256)[None,:]>>np.arange(8)[:,None])&1).astype(int)
D=np.array([V[i]^V[j] for i,j in edges])
F=np.vstack((np.ones(256,dtype=int),V,D))
out=Counter()
for k,s in exceptions:
    p=np.array(list(map(int,s)))
    M=2*k+1
    if k==3 and np.count_nonzero(p==3)>=27:
        # The maximum of sum_{uv} delta_uv on a mask of size t is
        # t(8-t) <= 12+t for every integer t. Exact marginal constraints
        # thus bound summed half-distances by (12*7+8*3)/2 = 54.
        required=int(sum(p-1))
        assert all(t*(8-t)<=12+t for t in range(9)) and required>54
        print("nonplanar complete obstruction",s,
              "sum of required half-distances",required,"exact upper bound",54,flush=True)
        continue
    fixed=np.array([2*M]+[2*k]*8)
    lo=np.r_[fixed,4*(p-1)]
    hi=np.r_[fixed,4*p]
    r=milp(np.zeros(256),integrality=np.ones(256),bounds=Bounds(0,2*M),
           constraints=LinearConstraint(F,lo,hi),options={"time_limit":3.0})
    ok=False
    if r.x is not None:
        x=np.rint(r.x).astype(int)
        ok=min(x)>=0 and np.all(lo<=F@x) and np.all(F@x<=hi)
    out[k,"twofold certified" if ok else "no twofold certificate obtained"]+=1
print("complete-metric twofold certificates",dict(out),flush=True)
```
