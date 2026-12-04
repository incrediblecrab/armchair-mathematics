```python
import os, shutil, subprocess, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="faceguard_", dir=".")).resolve()
print("Workspace:", work, flush=True)
print("Local tools:", {x: shutil.which(x) for x in ("plantri", "c++", "g++", "clang++")}, flush=True)

src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;

constexpr int L=16;
struct Map {
    int n=0, d[L]{};
    signed char rot[2][L][L];
    Map(){ memset(rot,-1,sizeof rot); }
    void face(int a,int b,int c,bool add) {
        for(int i=0;i<3;i++) {
            if(add) {
                assert(rot[0][a][b]<0 && rot[1][a][c]<0);
                rot[0][a][b]=c; rot[1][a][c]=b; ++d[a];
            } else {
                assert(rot[0][a][b]==c && rot[1][a][c]==b);
                rot[0][a][b]=rot[1][a][c]=-1; --d[a];
            }
            int t=a; a=b; b=c; c=t;
        }
    }
};
Map decode(int n,const string &s) {
    Map g; g.n=n; int p=0;
    for(int u=0;u<n;u++) {
        int d=g.d[u]=(unsigned char)s[p++];
        for(int i=0;i<d;i++) {
            int v=s[p+i], w=s[p+(i+1)%d];
            g.rot[0][u][v]=w; g.rot[1][u][w]=v;
        }
        p+=d;
    }
    assert(p==(int)s.size()); return g;
}
int root(int *p,int u){while(p[u]!=u) u=p[u]; return u;}
string canon(const Map &g,int *orbitMask=nullptr) {
    int md=*min_element(g.d,g.d+g.n), base[L]{}, par[L]{};
    unsigned bestSig=~0u;
    string best;
    for(int u=0;u<g.n;u++) if(g.d[u]==md)
    for(int v=0;v<g.n;v++) if(g.rot[0][u][v]>=0)
    for(int dir=0;dir<2;dir++) {
        auto &r=g.rot[dir];
        unsigned sig=0;
        for(int w=v,k=0;k<md;k++,w=r[u][w]) sig=16*sig+g.d[w];
        if(sig>bestSig) continue;
        if(sig<bestSig) { best.clear(); bestSig=sig; }
        int id[L], seq[L], start[L], len=1;
        fill(id,id+g.n,-1); seq[0]=u; id[u]=0; start[u]=v;
        string s; s.reserve(7*g.n-12);
        for(int i=0;i<len;i++) {
            int a=seq[i], b=start[a]; s.push_back(char(g.d[a]));
            do {
                if(id[b]<0) {id[b]=len; seq[len++]=b; start[b]=a;}
                s.push_back(char(id[b])); b=r[a][b];
            } while(b!=start[a]);
        }
        assert(len==g.n);
        if(best.empty() || s<best) {
            best=s;
            if(orbitMask) {copy(seq,seq+len,base); iota(par,par+len,0);}
        } else if(orbitMask && s==best) {
            for(int i=0;i<len;i++) {
                int a=root(par,base[i]), b=root(par,seq[i]); par[b]=a;
            }
        }
    }
    if(orbitMask) {
        int seen=0; *orbitMask=0;
        for(int i=0;i<g.n;i++) {
            int b=1<<root(par,i);
            if(!(seen&b)){seen|=b; *orbitMask|=1<<i;}
        }
    }
    return best;
}
void children(const Map &g,unordered_set<string>& out) {
    // Inverse of contracting a minimum-degree vertex to a chord-free
    // vertex of its link. A polygon with noncrossing chords has an ear.
    for(int u=0;u<g.n;u++)
    for(int a=0;a<g.n;a++) if(g.rot[0][u][a]>=0) {
        int x[4]={a};
        for(int j=1;j<4;j++) x[j]=g.rot[0][u][x[j-1]];
        for(int d=3;d<=5 && d-1<=g.d[u];d++) {
            if(d==3 && (u>a || u>x[1])) continue;
            bool ok=true;
            for(int i=0;i<g.n;i++) {
                int nd=g.d[i]+(i==u)*(4-d)+(i==a || i==x[d-2]);
                if(nd<d){ok=false;break;}
            }
            if(!ok) continue;
            Map h=g; int z=h.n++;
            for(int j=0;j<d-2;j++) h.face(u,x[j],x[j+1],false);
            for(int j=0;j<d-2;j++) h.face(z,x[j],x[j+1],true);
            h.face(u,a,z,true); h.face(u,z,x[d-2],true);
            out.insert(canon(h));
        }
    }
}
int main() {
    Map t; t.n=4;
    t.face(0,1,2,true); t.face(0,3,1,true);
    t.face(0,2,3,true); t.face(1,3,2,true);
    vector<string> level={canon(t)};
    long long choose[32][32]{};
    for(int i=0;i<32;i++) {
        choose[i][0]=choose[i][i]=1;
        for(int j=1;j<i;j++) choose[i][j]=choose[i-1][j-1]+choose[i-1][j];
    }
    const int known[]={1,1,2,5,14,50,233,1249,7595,49566};
    cout<<"base_order sphere_types marked_disks eligible_disks eligible_masks"<<endl;
    for(int n=4;n<=13;n++) {
        assert(level.size()==size_t(known[n-4]));
        ofstream file("spheres"+to_string(n)+".bin",ios::binary);
        unordered_set<string> next;
        long long disks=0, eligible=0, masks=0;
        for(auto &s:level) {
            Map g=decode(n,s); int orbits=0;
            string normalized=canon(g,&orbits); assert(normalized==s);
            file.put(char(orbits&255)); file.put(char(orbits>>8)); file.write(s.data(),s.size());
            for(int u=0;u<n;u++) if((orbits>>u)&1) {
                ++disks;
                int f=2*n-4-g.d[u], kmin=max(0,17-n);
                if(f>=kmin) ++eligible;
                for(int k=kmin;k<=f;k++) masks+=choose[f][k];
            }
            if(n<13) children(g,next);
        }
        file.close(); assert(file);
        cout<<n-1<<" "<<level.size()<<" "<<disks<<" "<<eligible<<" "<<masks<<endl;
        level.assign(next.begin(),next.end()); sort(level.begin(),level.end());
    }
}
'''
(work / "gen.cpp").write_text(src)
cc = next((shutil.which(x) for x in ("c++", "g++", "clang++") if shutil.which(x)), None)
if cc:
    subprocess.run([cc, "-O3", "-std=c++17", "gen.cpp", "-o", "gen"], cwd=work, check=True)
    subprocess.run([str(work / "gen")], cwd=work, check=True, timeout=250)
else:
    print("No C++ compiler; use a Python generator next.")
```
