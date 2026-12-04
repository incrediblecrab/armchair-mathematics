```python
import itertools as it
import shutil
import subprocess
import tempfile
from pathlib import Path
from collections import Counter

# Test all 12-terminal metric completions containing a unit C9, not only
# icosahedral restrictions. Odd girth pins every rim-to-rim label.
R = range(9)
rim = [[0 if i == j else (abs(i-j) if abs(i-j)%2 == 0 else 9-abs(i-j))//2
        for j in R] for i in R]
def tri(a,b,c):
    return 2*max(a,b,c) <= a+b+c <= 9
words = [a for a in it.product(range(1,5),repeat=9)
         if all(tri(rim[i][j],a[i],a[j]) for i in R for j in range(i))]
index = {a:i for i,a in enumerate(words)}
perms = [tuple((s+i*d)%9 for i in R) for s in R for d in (1,-1)]
images = [[index[tuple(a[i] for i in perm)] for a in words] for perm in perms]
first = [i for i in range(len(words)) if i == min(im[i] for im in images)]
masks = [a for a in range(128) if a.bit_count()==3]
dist = [[(a^b).bit_count()//2 for b in masks] for a in masks]
colors = []
def rec(v,groups):
    if len(v)==9:
        if dist[v[-1]][v[0]]==3:
            colors.append(v)
        return
    for j,z in enumerate(masks):
        if v and dist[v[-1]][j]!=3:
            continue
        if all(not (q&~z) or (q&z)<((q&~z)&-(q&~z)) for q in groups):
            rec(v+(j,),tuple(t for q in groups for t in (q&z,q&~z) if t))
rec((),(127,))
print("C9 rim: attachment words",len(words),"dihedral orbits",len(first),
      "ordered rim-coloring palette orbits",len(colors),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
struct Law{int t;U a;};
vector<array<int,9>> word,col;
vector<vector<Law>> laws;
vector<vector<U>> dom;
vector<vector<int>> edge;
int dis[35][35];U compat[5][35];
bool tri(int a,int b,int c){return max({a,b,c})*2<=a+b+c && a+b+c<=9;}
bool pair_ok(U a,U b,int p){
    while(a){int z=__builtin_ctzll(a);a&=a-1;if(compat[p][z]&b)return true;}
    return false;
}
bool triple(U a,U b,U c,int p,int q,int r){
    if(__builtin_popcountll(b)<__builtin_popcountll(a)){swap(a,b);swap(q,r);}
    if(__builtin_popcountll(c)<__builtin_popcountll(a)){swap(a,c);swap(p,r);}
    while(a){
        int z=__builtin_ctzll(a);a&=a-1;
        U b1=compat[p][z]&b,c1=compat[q][z]&c;
        if(b1 && c1 && pair_ok(b1,c1,r))return true;
    }
    return false;
}
int main(){
    int n,h,f;cin>>n>>h>>f;
    vector<int> first(f);for(int &x:first)cin>>x;
    word.resize(n);col.resize(h);
    for(auto &a:word)for(int &x:a)cin>>x;
    for(auto &a:col)for(int &x:a)cin>>x;
    for(auto &a:dis)for(int &x:a)cin>>x;
    for(int p=1;p<=4;p++)for(int i=0;i<35;i++)for(int j=0;j<35;j++)
        if(p-1<=dis[i][j] && dis[i][j]<=p)compat[p][i]|=U(1)<<j;
    edge.assign(n,vector<int>(n));dom.assign(n,vector<U>(h));laws.resize(n);
    for(int i=0;i<n;i++){
        for(int j=0;j<=i;j++)for(int p=1;p<=4;p++){
            bool ok=true;for(int u=0;u<9;u++)ok &=tri(word[i][u],word[j][u],p);
            if(ok)edge[i][j]=edge[j][i]=edge[i][j]|(1<<p);
        }
        for(int t=0;t<h;t++){
            U a=(U(1)<<35)-1;
            for(int u=0;u<9;u++)a&=compat[word[i][u]][col[t][u]];
            if(a){dom[i][t]=a;laws[i].push_back({t,a});}
        }
    }
    // Sort extras by word index. By applying one common dihedral symmetry,
    // the smallest word can always be made the representative of its orbit.
    long long total=0,bad=0,one=0,two=0,work=0;
    for(int i:first){
        one+=laws[i].empty();
        for(int j=i;j<n;j++){
            if(!edge[i][j])continue;
            array<vector<array<U,3>>,5> both;
            for(int p=1;p<=4;p++)if(edge[i][j]>>p&1){
                for(auto [t,a]:laws[i]){
                    U b=dom[j][t];
                    if(b && pair_ok(a,b,p))both[p].push_back({U(t),a,b});
                }
                two+=both[p].empty();
            }
            for(int k=j;k<n;k++){
                if(!edge[i][k] || !edge[j][k])continue;
                for(int p=1;p<=4;p++)if(edge[i][j]>>p&1)
                for(int q=1;q<=4;q++)if(edge[i][k]>>q&1)
                for(int r=1;r<=4;r++)if((edge[j][k]>>r&1) && tri(p,q,r)){
                    ++total;bool ok=false;
                    for(auto [t,a,b]:both[p]){
                        auto c=dom[k][t];++work;
                        if(c && triple(a,b,c,p,q,r)){ok=true;break;}
                    }
                    if(!ok && ++bad<=6){
                        cout<<"complete integral failure, spoke words ";
                        for(int x:{i,j,k}){for(int y:word[x])cout<<y;cout<<" ";}
                        cout<<" extra labels "<<p<<q<<r<<endl;
                    }
                }
            }
        }
    }
    cout<<"C9 + 1,2 extras: integral failures "<<one<<","<<two
        <<"; C9 + 3 extras: tested "<<total<<" integral failures "<<bad
        <<" rim-law probes "<<work<<endl;
}
'''
data="\n".join(["%d %d %d"%(len(words),len(colors),len(first)),
                " ".join(map(str,first))]+
               [" ".join(map(str,row)) for rows in (words,colors,dist) for row in rows])
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"rim.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-O3","-std=c++17",
                    str(p/"rim.cpp"),"-o",str(p/"rim")],check=True)
    subprocess.run([str(p/"rim")],input=data,text=True,check=True)
```
