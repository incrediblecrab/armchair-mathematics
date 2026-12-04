```python
import itertools as it
import shutil
import subprocess
import tempfile
from pathlib import Path
import networkx as nx

# Exact fractional subfamily certificate. Use one idle color and a mixture
# of complementary cuts of total mass 6. A unit edge (p=4) must be cut.
# Contract each bipartite unit component after switching by its parity.
# Between different components, choose a switched half-cut distance in [1,2]
# in the intersection of all parallel-edge intervals. Divided by 3 these
# are in [1/3,2/3], hence satisfy every cycle inequality on the simple
# planar contraction. The K5-minor-free cut-polytope theorem realizes them.
# An internal edge must permit the forced distance 0 or 3. Count exactly
# which unit skeletons guarantee this certificate for EVERY eligible profile.
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
auts=[[ix[tuple(sorted((f[u],f[v])))] for u,v in E]
      for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
odd=[]
def walk(s,path):
    for w in G[path[-1]]:
        if w==s and len(path) in (3,5,7) and path[1]<path[-1]:
            odd.append(sum(1<<ix[tuple(sorted((u,v)))]
                           for u,v in zip(path,path[1:]+(s,))))
        elif w>s and w not in path and len(path)<7:
            walk(s,path+(w,))
for v in G:
    walk(v,(v,))
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;
using V=uint64_t;
int eu[30],ev[30],saved[4]={-1,-1,-1,-1};
vector<V> seen(1<<24);
U im[120][3][1024];
vector<U> closing[30];
long long rep[31][4],labeled[31][4];
int typ(U x){
    // Codes: 0 universally balanced; 1 eligible internal obstruction;
    // 2 eligible parallel obstruction but no internal one; 3 odd unit cycle.
    int d[12][12],s[12];
    for(int i=0;i<12;i++){
        fill(d[i],d[i]+12,40);d[i][i]=0;s[i]=i;
    }
    for(int e=0;e<30;e++)if(x>>e&1)
        d[eu[e]][ev[e]]=d[ev[e]][eu[e]]=1;
    for(int k=0;k<12;k++)for(int i=0;i<12;i++)if(d[i][k]<40)
        for(int j=0;j<12;j++)d[i][j]=min(d[i][j],d[i][k]+d[k][j]);
    for(int i=0;i<12;i++)for(int j=0;j<i;j++)if(d[i][j]<40){s[i]=j;break;}
    for(int e=0;e<30;e++)if(x>>e&1){
        int u=eu[e],v=ev[e];
        if(!((d[s[u]][u]^d[s[v]][v])&1))return 3;
    }
    for(int e=0;e<30;e++)if(!(x>>e&1)){
        int h=d[eu[e]][ev[e]];
        if(h>=40)continue;
        int forced=(h&1)?3:0;
        for(int p=1;p<=3;p++){
            int oddlen=h+((h&1)?2*p:9-2*p);
            if(oddlen>=9 && (forced<p-1 || forced>p))return 1;
        }
    }
    for(int e=0;e<30;e++){
        int a=eu[e],b=ev[e];
        if(s[a]==s[b])continue;
        for(int f=0;f<e;f++){
            int c=eu[f],v=ev[f];
            if(s[a]==s[v])swap(c,v);
            if(s[a]!=s[c] || s[b]!=s[v])continue;
            int h=d[a][c]+d[b][v];
            // If transport switches disagree, two label-3 edges give
            // the largest conflicting low-cost sum (3+3); if they agree,
            // labels 1 and 3 give 2+3. The other odd route is longer.
            if(h+((h&1)?6:5)>=9)return 2;
        }
    }
    return 0;
}
void census(int j,U x,int t){
    if(j==30){
        if(seen[x>>6]>>(x&63)&1)return;
        int kind=typ(x),sz=0;
        for(int a=0;a<120;a++){
            U z=im[a][0][x&1023]|im[a][1][(x>>10)&1023]|im[a][2][x>>20];
            V bit=V(1)<<(z&63);
            if(!(seen[z>>6]&bit)){seen[z>>6]|=bit;++sz;}
        }
        rep[t][kind]++;labeled[t][kind]+=sz;
        if(saved[kind]<0 || t<saved[kind]){
            saved[kind]=t;
            if(kind)cout<<"witness kind="<<kind<<" unit count="<<t<<" F="<<x<<endl;
        }
        return;
    }
    census(j+1,x,t);
    for(U c:closing[j])if((x&c)==c)return;
    census(j+1,x|(U(1)<<j),t+1);
}
int main(){
    for(int i=0;i<30;i++)cin>>eu[i]>>ev[i];
    for(int i=0;i<120;i++){
        int perm[30];for(int&v:perm)cin>>v;
        for(int q=0;q<3;q++)for(int j=1;j<1024;j++)
            im[i][q][j]=im[i][q][j&(j-1)]|(U(1)<<perm[10*q+__builtin_ctz(j)]);
    }
    int z;cin>>z;while(z--){U c;cin>>c;int j=31-__builtin_clz(c);
        closing[j].push_back(c^(U(1)<<j));}
    auto start=chrono::steady_clock::now();
    census(0,0,0);
    for(int j=0;j<=30;j++){
        long long a=0;for(auto u:rep[j])a+=u;if(!a)continue;
        cout<<"units="<<j<<" orbit counts (universal,internal,parallel,odd)";
        for(auto u:rep[j])cout<<" "<<u;
        cout<<" labeled";for(auto u:labeled[j])cout<<" "<<u;cout<<endl;
    }
    cout<<"seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
'''
data="\n".join([" ".join(map(str,e)) for e in E]+[" ".join(map(str,a)) for a in auts]+
               [str(len(odd)),*map(str,odd)])
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"balance.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-O3","-std=c++17",
                    str(p/"balance.cpp"),"-o",str(p/"balance")],check=True)
    subprocess.run([str(p/"balance")],input=data,text=True,check=True)
```
