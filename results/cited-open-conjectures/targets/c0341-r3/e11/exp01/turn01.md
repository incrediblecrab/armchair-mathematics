```python
import os, shutil, subprocess, tempfile
from pathlib import Path

# Reconstruct the missing library. Vertex order: rim 0,...,4, then hubs 5,6.
# A profile string is rim edges i--(i+1), spokes 5--i, spokes 6--i.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using V=array<int,5>;
struct Entry { bool ok; U cuts; };
const int n=5,k=5,Q=k+1,g=2*k+3;
int ipow(int a,int b){int x=1;while(b--)x*=a;return x;}
bool valid(const V &p,int m,int G){
    int e=0,o=999;
    for(int i=0;i<m;i++){
        int a=2*p[i],b=G-a;
        if(a<0||b<0)return false;
        int E=min(e+a,o+b),O=min(o+a,e+b);
        e=E;o=O;
    }
    return o>=G;
}
vector<Entry> table(vector<int> cyc){
    int m=cyc.size();
    vector<Entry> out(ipow(Q,m));
    for(int h=0;h<(int)out.size();h++){
        int x=h; V p{};
        for(int i=0;i<m;i++){p[i]=1+x%Q;x/=Q;}
        bool ok=valid(p,m,g); U mask=0;
        if(ok)for(int c=0;c<64;c++){
            V s=p;
            for(int i=0;i<m;i++)
                s[i]-=((2*c>>cyc[i])^(2*c>>cyc[(i+1)%m]))&1;
            if(valid(s,m,g-2))mask|=U(1)<<c;
        }
        out[h]={ok,mask};
    }
    return out;
}
string rep(const V&r,const V&a,const V&b,bool justrim){
    string best(16,'9');
    for(int t=0;t<n;t++)for(int d:{-1,1})for(int sw=0;sw<(justrim?1:2);sw++){
        string z;
        for(int i=0;i<n;i++)z+=char('0'+r[(t+d*i+(d<0?-1:0)+10)%n]);
        if(!justrim)for(int j=0;j<2;j++)for(int i=0;i<n;i++)
            z+=char('0'+((sw^j)?b:a)[(t+d*i+10)%n]);
        best=min(best,z);
    }
    return best;
}
struct Star{int id;U up,dn;V pre,suf;};
int main(){
    vector<vector<Entry>> A,B,D;
    vector<pair<int,int>> diag;
    auto R=table({0,1,2,3,4});
    for(int i=0;i<n;i++){
        A.push_back(table({i,(i+1)%n,5}));
        B.push_back(table({i,(i+1)%n,6}));
        for(int j=i+2;j<n;j++)if(!(i==0&&j==n-1)){
            diag.push_back({i,j});D.push_back(table({i,5,j,6}));
        }
    }
    vector<V> words(R.size());
    for(int id=0;id<(int)words.size();id++){
        int x=id;for(int &v:words[id]){v=1+x%Q;x/=Q;}
    }
    set<string> irreducible;
    uint64_t pairs=0,eligible=0;
    for(int id=0;id<(int)words.size();id++){
        const V&r=words[id];string plain;for(int v:r)plain+=char('0'+v);
        if(!R[id].ok||plain!=rep(r,r,r,true))continue;
        vector<Star> stars;
        for(int j=0;j<(int)words.size();j++){
            const V&s=words[j];Star w{};w.id=j;w.up=w.dn=R[id].cuts;
            bool ok=true;
            for(int i=0;i<n;i++){
                int h=r[i]-1+Q*((s[(i+1)%n]-1)+Q*(s[i]-1));
                if(!A[i][h].ok){ok=false;break;}
                w.up&=A[i][h].cuts;w.dn&=B[i][h].cuts;
            }
            if(!ok)continue;
            for(int l=0;l<(int)diag.size();l++){
                auto [u,v]=diag[l];
                w.pre[l]=(s[u]-1)+Q*(s[v]-1);
                w.suf[l]=Q*Q*((s[v]-1)+Q*(s[u]-1));
            }
            stars.push_back(w);
        }
        for(int i=0;i<(int)stars.size();i++)for(int j=i;j<(int)stars.size();j++){
            pairs++;
            const auto &a=stars[i],&b=stars[j];
            U cuts=a.up&b.dn;bool ok=true;
            for(int l=0;l<(int)diag.size();l++){
                const auto &e=D[l][a.pre[l]+b.suf[l]];
                if(!e.ok){ok=false;break;}
                cuts&=e.cuts;
            }
            if(ok){
                eligible++;
                if(!cuts)irreducible.insert(rep(r,words[a.id],words[b.id],false));
            }
        }
    }
    cout<<"rim-canonical unordered star pairs "<<pairs<<", eligible "<<eligible
        <<", irreducible automorphism orbits "<<irreducible.size()<<"\n";
    for(auto &s:irreducible)cout<<s<<"\n";
}
'''
with tempfile.TemporaryDirectory() as td:
    f = Path(td)/"census.cpp"
    f.write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    if cc:
        exe = str(Path(td)/"census")
        subprocess.run([cc,"-std=c++17","-O3",str(f),"-o",exe],check=True)
        print(subprocess.check_output([exe],text=True,timeout=260),end="")
    else:
        print("No C++ compiler; use vectorized Python for the census.")
```
