```python
import os, shutil, subprocess, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="egz13_"))
cc = next((shutil.which(x) for x in ("g++", "clang++", "c++") if shutil.which(x)), None)
print("work:", work, "compiler:", cc, flush=True)
if cc is None:
    print("No C++ accelerator; use a Python orbit generator next.")
else:
    src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
int plus3[81][81], minus3[81], dig[81][4], planeid[81][40];
U rnd[128];
U mix(U x){
    x+=0x9e3779b97f4a7c15ULL;
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
void init(){
    for(int a=0;a<81;a++)for(int x=a,i=0;i<4;i++,x/=3)dig[a][i]=x%3;
    for(int a=0;a<81;a++)for(int b=0;b<81;b++)
        for(int p=1,i=0;i<4;i++,p*=3)plus3[a][b]+=p*((dig[a][i]+dig[b][i])%3);
    for(int a=0;a<81;a++)minus3[a]=plus3[a][a];
    int n=0;
    for(int u=1;u<81;u++)if(u<minus3[u]){
        for(int a=0;a<81;a++){
            int t=0;for(int i=0;i<4;i++)t+=dig[a][i]*dig[u][i];
            planeid[a][n]=3*n+t%3;
        }
        n++;
    }
    assert(n==40);
    for(int i=0;i<128;i++)rnd[i]=mix(i);
}
struct Cap{
    int n; array<int,13>a{}; array<bool,81>have{};
    array<U,13> vertex{};
    array<array<int,13>,13> edge{};
    U key;
    void invariants(){
        int cnt[120]{},dir[81]{},mid[81]{};
        have.fill(false); key=0;
        for(int i=0;i<n;i++){
            int x=a[i];have[x]=true;
            for(int H:planeid[x])cnt[H]++;
            for(int j=0;j<i;j++){
                int y=a[j],d=plus3[x][minus3[y]];
                dir[min(d,minus3[d])]++;mid[plus3[x][y]]++;
            }
        }
        for(int i=0;i<n;i++){
            U v=0;int x=a[i];
            for(int H:planeid[x])v+=rnd[cnt[H]];
            for(int j=0;j<n;j++)if(i!=j){
                int y=a[j],d=plus3[x][minus3[y]];
                int z=16*dir[min(d,minus3[d])]+mid[plus3[x][y]];
                edge[i][j]=z; v+=mix(200+z);
            }
            vertex[i]=v; key+=mix(v);
        }
    }
};
// Each source contains the standard affine basis in positions 0..4.
// Hashes only prune. Acceptance checks the image of the entire cap.
bool maps(const Cap&s,const Cap&t,int dep,array<int,5>&f,unsigned used){
    if(dep==5){
        int axis[4][3]{};
        for(int i=0;i<4;i++){
            int b=plus3[t.a[f[i+1]]][minus3[t.a[f[0]]]];
            axis[i][1]=b;axis[i][2]=minus3[b];
        }
        // Verify all images distinct as well: a singular affine map is not an equivalence.
        bool seen[81]{};
        for(int i=0;i<s.n;i++){
            int b=t.a[f[0]];for(int j=0;j<4;j++)b=plus3[b][axis[j][dig[s.a[i]][j]]];
            if(!t.have[b]||seen[b])return false;
            seen[b]=true;
        }
        // The image is the target, which contains a frame, so the map is nonsingular.
        return true;
    }
    for(int i=0;i<t.n;i++)if(!(used>>i&1)&&s.vertex[dep]==t.vertex[i]){
        bool ok=true;
        for(int j=0;j<dep;j++)if(s.edge[dep][j]!=t.edge[i][f[j]]){ok=false;break;}
        if(ok){ f[dep]=i;if(maps(s,t,dep+1,f,used|(1u<<i)))return true; }
    }
    return false;
}
int main(){
    init();
    Cap base{};base.n=5;base.a={0,1,3,9,27};base.invariants();
    vector<Cap> cur{base};
    ofstream out("caps.txt");
    for(int n=5;n<=13;n++){
        cout<<"h "<<n<<" unweighted affine orbits "<<cur.size()<<endl;
        for(const auto&s:cur){for(int i=0;i<n;i++)out<<s.a[i]<<(i+1==n?'\n':' ');}
        out.flush();
        if(n==13)break;
        unordered_map<U,vector<int>> buckets;vector<Cap> next;
        for(const auto&s:cur){
            auto bad=s.have;
            for(int i=0;i<n;i++)for(int j=0;j<i;j++)bad[minus3[plus3[s.a[i]][s.a[j]]]]=true;
            for(int p=0;p<81;p++)if(!bad[p]){
                Cap t=s;t.a[n]=p;t.n=n+1;t.invariants();
                bool old=false;array<int,5> f;
                auto&bucket=buckets[t.key];
                for(int idx:bucket)if(maps(t,next[idx],0,f,0)){old=true;break;}
                if(!old){bucket.push_back((int)next.size());next.push_back(t);}
            }
        }
        cur.swap(next);
    }
}
'''
    (work/"caps.cpp").write_text(src)
    subprocess.run([cc,"-std=c++17","-O3","caps.cpp","-o","caps"], cwd=work, check=True)
    subprocess.run([str(work/"caps")], cwd=work, check=True, timeout=265)
    print("saved", (work/"caps.txt").stat().st_size, "bytes", flush=True)
```
