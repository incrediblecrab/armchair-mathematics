```python
from pathlib import Path
import subprocess, time

work = Path("tri_patch_1618")
work.mkdir(exist_ok=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
using namespace std;
using B=uint8_t;
using M=uint32_t;
constexpr int K=20;
struct G {
    int n=0;
    B d[K]{}, a[K][K]{};
    M nb[K]{};
    void addrow(int v,int w){a[v][d[v]++]=w; nb[v]|=1u<<w;}
    bool load(istream& f,int m){
        string s(7*m-12,0);
        if(!f.read(&s[0],s.size())){assert(f.gcount()==0);return false;}
        *this=G{}; n=m; int j=0;
        for(int v=0;v<n;v++){int k=B(s[j++]);while(k--)addrow(v,B(s[j++]));}
        assert(j==(int)s.size()); return true;
    }
    void check() const {
        int e=0;
        for(int v=0;v<n;v++){
            assert(d[v]>=4 && __builtin_popcount(nb[v])==d[v] && !(nb[v]>>v&1));
            e+=d[v];
            for(int j=0;j<d[v];j++){
                int w=a[v][j], u=a[v][(j+1)%d[v]], k=0;
                while(k<d[w] && a[w][k]!=u)k++;
                assert(k<d[w] && a[w][(k+1)%d[w]]==v);
                assert(__builtin_popcount(nb[v]&nb[w])==2);
            }
        }
        assert(e==6*n-12);
    }
};
G split(const G& p,int v,int i,int j){
    G g=p;
    int t=g.n++,a=p.a[v][i],b=p.a[v][j],d=p.d[v];
    g.d[v]=0;g.nb[v]=0;
    for(int k=i;k<=j;k++)g.addrow(v,p.a[v][k]);
    g.addrow(v,t);
    for(int k=j;;k=(k+1)%d){
        int w=p.a[v][k];g.addrow(t,w);
        if(w==a)break;
    }
    g.addrow(t,v);
    for(int k=j;;k=(k+1)%d){
        int w=p.a[v][k],l=0;
        while(g.a[w][l]!=v)l++;
        if(w==a || w==b){
            if(w==a)l++;
            for(int h=g.d[w];h>l;h--)g.a[w][h]=g.a[w][h-1];
            g.a[w][l]=t;g.d[w]++;g.nb[w]|=1u<<t;
        }else{
            g.a[w][l]=t;g.nb[w]^=(1u<<t)|(1u<<v);
        }
        if(w==a)break;
    }
    return g;
}
int rankedge(const G& g,int v,int w){
    return 32*min(g.d[v],g.d[w])+max(g.d[v],g.d[w]);
}
bool contractible(const G& g,int v,int w){
    M a=g.nb[v]&~g.nb[w]&~(1u<<w), b=g.nb[w]&~g.nb[v]&~(1u<<v);
    while(a){int z=__builtin_ctz(a);a&=a-1;if(g.nb[z]&b)return false;}
    return true;
}
bool eligible(const G& g,int v,int w){
    int r=rankedge(g,v,w);
    if(r==132)return true;
    for(int x=0;x<g.n;x++)if(32*g.d[x]+4<r){
        for(int j=0;j<g.d[x];j++){
            int y=g.a[x][j];
            if(g.d[y]<g.d[x] || (g.d[y]==g.d[x] && y<x))continue;
            if(rankedge(g,x,y)<r && contractible(g,x,y))return false;
        }
    }
    return true;
}
string canon(const G& g){
    // Select flags by a local degree signature, then minimize the exact rooted map code.
    struct Flag{B v,j;int dir;};
    Flag flags[6*K]; int nf=0; uint32_t best=0;
    int lo=*min_element(g.d,g.d+g.n);
    for(int v=0;v<g.n;v++)if(g.d[v]==lo){
        int d=g.d[v];
        for(int j=0;j<d;j++)for(int dir:{1,-1}){
            auto deg=[&](int k){return unsigned(g.d[g.a[v][(j+dir*k+d)%d]]);};
            uint32_t sig=(deg(0)<<20)|(deg(1)<<15)|(deg(-1)<<10)|(deg(2)<<5)|deg(-2);
            if(sig>best){nf=0;best=sig;}
            if(sig==best)flags[nf++]={B(v),B(j),dir};
        }
    }
    string out;
    for(int h=0;h<nf;h++){
        auto [v,j,dir]=flags[h];
        B id[K]{},q[K],par[K],s[7*K]; int len=0,nq=1;
        q[0]=v;id[v]=1;
        for(int i=0;i<nq;i++){
            int z=q[i],d=g.d[z],k=0;
            if(!i)k=j;else while(g.a[z][k]!=par[i])k++;
            s[len++]=d;
            for(int b=0;b<d;b++){
                int w=g.a[z][k];
                if(!id[w]){par[nq]=z;q[nq++]=w;id[w]=nq;}
                s[len++]=id[w]-1;
                k+=dir;if(k==d)k=0;if(k<0)k=d-1;
            }
        }
        assert(nq==g.n && len==7*g.n-12);
        if(out.empty() || char_traits<char>::compare((char*)s,out.data(),len)<0)
            out.assign((char*)s,len);
    }
    return out;
}
string fn(int n){return "maps"+to_string(n)+".bin";}
int main(int argc,char**argv){
    int first=atoi(argv[1]),last=atoi(argv[2]);
    if(first==6){
        G g;g.n=6;
        for(int i=0;i<4;i++){
            for(int x:{4,(i+3)%4,5,(i+1)%4})g.addrow(i,x);
            g.addrow(4,i);g.addrow(5,3-i);
        }
        g.check();ofstream(fn(6),ios::binary)<<canon(g); first++;
    }
    for(int n=first;n<=last;n++){
        ifstream in(fn(n-1),ios::binary);assert(in);
        ofstream out(fn(n)+".part",ios::binary);assert(out);
        unordered_set<string> seen;
        size_t np=0,ne=0;G p;
        while(p.load(in,n-1)){
            np++;
            for(int v=0;v<p.n;v++)for(int i=0;i<p.d[v];i++)
            for(int j=i+2;j<p.d[v] && j-i<=p.d[v]-2;j++){
                G g=split(p,v,i,j);
                if(!eligible(g,v,n-1))continue;
                ne++;string s=canon(g);
                if(seen.insert(s).second){g.check();out<<s;}
            }
        }
        assert(np>0 && out.good());out.close();
        assert(rename((fn(n)+".part").c_str(),fn(n).c_str())==0);
        cout<<n<<" parents "<<np<<" eligible splits "<<ne<<" distinct "<<seen.size()<<endl;
    }
}
'''
(work/"gen.cpp").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","gen.cpp","-o","gen"],cwd=work,check=True)
t=time.monotonic()
p=subprocess.run(["./gen","6","16"],cwd=work,capture_output=True,text=True,timeout=240)
print(p.stdout,p.stderr,"return",p.returncode,"seconds",round(time.monotonic()-t,2))
```
