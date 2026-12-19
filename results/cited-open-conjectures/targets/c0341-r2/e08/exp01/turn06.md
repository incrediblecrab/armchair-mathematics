```python
import subprocess, tempfile
from pathlib import Path

cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U=uint64_t;
using V=vector<U>;
using T=array<int,6>;
using P4=array<int,4>;
int k,L,P,n3,n6,id[4][4],nw;
vector<int> pals, lookup;
vector<P4> orbit;
map<array<int,16>,int> orbitid;
array<int,16> key(P4 p){
    array<int,16> a{};
    for(int c=0;c<2*k+1;c++){
        int z=0;for(int i=0;i<4;i++)z|=((p[i]>>c)&1)<<i;
        a[z]++;
    }
    return a;
}
void grow(int v,P4 p,vector<int> cells){
    if(v==4){orbitid[key(p)]=orbit.size();orbit.push_back(p);return;}
    auto rec=[&](auto&& self,int i,int left,int val)->void{
        if(i==(int)cells.size()){
            if(left)return;
            vector<int>b;
            for(int c:cells){if(c&val)b.push_back(c&val);if(c&~val)b.push_back(c&~val);}
            p[v]=val;grow(v+1,p,b);return;
        }
        int z=cells[i],take=0;
        for(int t=0;;t++){
            self(self,i+1,left-t,val|take);
            if(t==left||!z)break;
            int bit=z&-z;take|=bit;z^=bit;
        }
    };
    rec(rec,0,k,0);
}
int J(int u,int v){return k-__builtin_popcount((unsigned)(u&v));}
int enc(T t){int z=0;for(int x:t)z=z*P+x;return z;}
bool tri(int x,int y,int z){return 2*max({x,y,z})<=x+y+z&&x+y+z<=L;}
struct Met{T t;int rot;vector<int> sides,eligible;V universal;};
vector<Met> ms;
vector<int> sidecode,rotorb;
struct Len{int e,o;};
Len join(Len a,Len b){return {min(a.e+b.e,a.o+b.o),min(a.e+b.o,a.o+b.e)};}
void sides(){
    for(int z=0;z<n6*P;z++){
        int e[7],r=z;for(int &x:e){x=r%P;r/=P;}
        if(!tri(e[0],e[3],e[6])||!tri(e[2],e[4],e[6]))continue;
        int li[]={0,1,2,-1},ri[]={3,-1,4,5};
        auto len=[&](int i)->Len{return {2*e[i],L-2*e[i]};};
        T lo{},hi{};bool ok=true;
        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
            Len u{2*L,2*L};
            auto upd=[&](Len v){u={min(u.e,v.e),min(u.o,v.o)};};
            if(li[i]>=0&&li[j]>=0)upd(join(len(li[i]),len(li[j])));
            if(ri[i]>=0&&ri[j]>=0)upd(join(len(ri[i]),len(ri[j])));
            if(li[i]>=0&&ri[j]>=0)upd(join(join(len(li[i]),len(6)),len(ri[j])));
            if(ri[i]>=0&&li[j]>=0)upd(join(join(len(ri[i]),len(6)),len(li[j])));
            int h=id[i][j];lo[h]=max(0,(L-u.o)/2);hi[h]=min(P-1,u.e/2);
            ok &= lo[h]<=hi[h];
        }
        if(!ok)continue;
        int s=sidecode.size();sidecode.push_back(z);
        auto fill=[&](auto&& self,int i,int code)->void{
            if(i==6){int t=lookup[code];if(t>=0)ms[t].sides.push_back(s);return;}
            for(int v=lo[i];v<=hi[i];v++)self(self,i+1,code*P+v);
        };
        fill(fill,0,0);
    }
}
vector<U> cov;
bool get(const U*b,int x){return (b[x>>6]>>(x%64))&1;}
void coverage(int o,const vector<vector<int>>& ds){
    auto p=orbit[o];int n=pals.size();vector<int>a(n),b(n);
    for(int i=0;i<n;i++){
        int c=pals[i];
        a[i]=J(p[0],c)+P*(J(p[1],c)+P*J(p[2],c));
        b[i]=n3*(J(p[0],c)+P*(J(p[2],c)+P*J(p[3],c)));
    }
    vector<unsigned char> vals(n6);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        vals[a[i]+b[j]]|=3u<<ds[i][j];
    // Distances j admit d=j or j+1. Shift along each of the six spoke axes.
    for(int step=1;step<n6;step*=P)
        for(int x=0;x<n6;x+=step*P)
            for(int i=x+step*P-1;i>=x+step;i--)vals[i]|=vals[i-step];
    for(int s=0;s<(int)sidecode.size();s++){
        int z=sidecode[s];
        if((vals[z%n6]>>(z/n6))&1)cov[s*nw+(o>>6)]|=U(1)<<(o%64);
    }
}
struct Sig{V bits;int s;};
bool sub(const V&a,const V&b){for(int w=0;w<(int)a.size();w++)if(a[w]&~b[w])return false;return true;}
vector<Sig> antichain(const vector<int>& ss,const vector<int>& elig){
    vector<Sig> r;int w=(elig.size()+63)/64;
    for(int s:ss){
        V b(w);const U* c=&cov[s*nw];
        for(int j=0;j<(int)elig.size();j++)if(get(c,elig[j]))b[j/64]|=U(1)<<(j%64);
        bool dom=false;for(auto &z:r)if(sub(z.bits,b)){dom=true;break;}
        if(dom)continue;
        r.erase(remove_if(r.begin(),r.end(),[&](const Sig&z){return sub(b,z.bits);}),r.end());
        r.push_back({move(b),s});
    }return r;
}
int main(int argc,char**argv){
    k=atoi(argv[1]);L=2*k+3;P=k+2;n3=P*P*P;n6=n3*n3;
    int m=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)id[i][j]=id[j][i]=m++;
    lookup.assign(n6,-1);
    for(int z=0;z<n6;z++){
        T t{};int r=z;for(int i=5;i>=0;i--){t[i]=r%P;r/=P;}
        bool ok=true;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int h=j+1;h<4;h++)
            ok &= tri(t[id[i][j]],t[id[j][h]],t[id[i][h]]);
        if(ok){lookup[z]=ms.size();ms.push_back({t,0,{},{},{}});}
    }
    for(auto &m:ms){
        T t{};for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)t[id[i][j]]=m.t[id[(i+1)%4][(j+1)%4]];
        m.rot=lookup[enc(t)];
    }
    sides();int full=(1<<(2*k+1))-1;
    for(int x=0;x<=full;x++)if(__builtin_popcount((unsigned)x)==k)pals.push_back(x);
    grow(0,{0,0,0,0},{full});
    if(orbitid.size()!=orbit.size())return 2;
    nw=(orbit.size()+63)/64;cov.resize(sidecode.size()*nw);
    vector<vector<int>> ds(pals.size(),vector<int>(pals.size()));
    for(int i=0;i<(int)pals.size();i++)for(int j=0;j<(int)pals.size();j++)ds[i][j]=J(pals[i],pals[j]);
    for(int o=0;o<(int)orbit.size();o++){
        P4 p=orbit[o];rotorb.push_back(orbitid.at(key({p[1],p[2],p[3],p[0]})));
        T t{};for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)t[id[i][j]]=J(p[i],p[j]);
        for(int mask=0;mask<64;mask++){
            T q=t;for(int j=0;j<6;j++)q[j]+=(mask>>j)&1;
            int h=lookup[enc(q)];if(h>=0)ms[h].eligible.push_back(o);
        }
        coverage(o,ds);
    }
    for(auto &m:ms){
        m.universal.assign(nw,~U(0));
        for(int s:m.sides)for(int w=0;w<nw;w++)m.universal[w]&=cov[s*nw+w];
    }
    long long pairs=0,allpairs=0,bad=0,reduced=0;
    int exceptional=0,minhard=100000,maxant=0;
    for(auto &m:ms){
        auto &r=ms[m.rot];pairs+=m.sides.size();allpairs+=(long long)m.sides.size()*r.sides.size();
        bool easy=false;vector<int> er;
        for(int o:m.eligible){er.push_back(rotorb[o]);easy|=get(m.universal.data(),o)&&get(r.universal.data(),rotorb[o]);}
        if(easy)continue;
        exceptional++;
        auto a=antichain(m.sides,m.eligible),b=antichain(r.sides,er);
        maxant=max(maxant,(int)max(a.size(),b.size()));
        for(auto &x:a)for(auto &y:b){
            reduced++;int overlap=0;
            for(int j=0;j<(int)x.bits.size();j++)overlap+=__builtin_popcountll(x.bits[j]&y.bits[j]);
            minhard=min(minhard,overlap);
            if(!overlap && ++bad<=3){
                cout<<"unscaled miss k="<<k<<" t=";for(int v:m.t)cout<<v<<",";
                cout<<" left,right side codes="<<sidecode[x.s]<<","<<sidecode[y.s]<<endl;
            }
        }
    }
    cout<<"k="<<k<<" metrics="<<ms.size()<<" metric/side pairs="<<pairs<<" ordered gluings="<<allpairs
        <<" exceptional metrics="<<exceptional<<" maximal antichain size="<<maxant
        <<" minimal signature pairs="<<reduced<<" minimum exceptional overlap="<<minhard
        <<" disjoint minimal signature pairs="<<bad<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"m.cpp").write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"m.cpp"),"-o",str(p/"m")],check=True)
    for k in (2,3,4):
        subprocess.run([str(p/"m"),str(k)],check=True,timeout=140)
```
