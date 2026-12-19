```python
import base64
import shutil
import subprocess
import tempfile
import zlib
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Row=array<int,12>; using Half=array<int,6>; using Vec=array<int,78>;
using U=uint64_t;
constexpr int ds[]={3,4,6,12},units[]={1,5,7,11};
int mn[7][7][4];
int rot(int m,int h){h%=12;return ((m<<h)|(m>>(12-h)))&4095;}
int pop(int x){return __builtin_popcount(unsigned(x));}
void bounds(){
    static int dp[4096][7];dp[0][0]=1;
    for(auto& a:mn)for(auto& b:a)fill(b,b+4,12);
    for(int mask=0;mask<4096;mask++){
        int n=pop(mask);if(n>6)continue;
        if(mask){
            int p=mask&(mask-1),h=__builtin_ctz(unsigned(mask));
            for(int k=0;k<=n;k++)dp[mask][k]=dp[p][k]|(k?rot(dp[p][k-1],h):0);
        }
        for(int k=0;k<=n;k++)for(int t=0;t<4;t++){
            int q=0;
            for(int h=0;h<12;h++)if(dp[mask][k]>>h&1)q|=1<<(h%ds[t]);
            mn[n][k][t]=min(mn[n][k][t],pop(q)-1);
        }
    }
}
struct Order{
    int n=0,c[12]{},h[12]{},suf[13][13]{},upper[13][4]{};
    Order(const Row& r){
        vector<pair<int,int>> v;
        for(int h=0;h<12;h++)if(r[h])v.push_back({r[h],h});
        sort(v.rbegin(),v.rend());n=v.size();suf[n][0]=1;
        for(int i=n-1;i>=0;i--){
            c[i]=v[i].first;h[i]=v[i].second;
            for(int l=0;l<=12;l++)for(int k=0;k<=min(l,c[i]);k++)
                suf[i][l]|=rot(suf[i+1][l-k],k*h[i]);
            for(int t=0;t<4;t++){
                int m=0;for(int k=0;k<=c[i];k++)m=max(m,mn[c[i]][k][t]);
                upper[i][t]=m+upper[i+1][t];
            }
        }
    }
    bool generic(int i,int rem,int target,array<int,4> need){
        if(!(suf[i][rem]>>target&1))return false;
        bool done=true;
        for(int t=0;t<4;t++){if(need[t]>upper[i][t])return false;done&=need[t]<=0;}
        if(done)return true;
        if(i==n)return false;
        for(int j=0;j<=c[i];j++){
            int k=(c[i]/2+j)%(c[i]+1);if(k>rem)continue;
            auto v=need;for(int t=0;t<4;t++)v[t]-=mn[c[i]][k][t];
            if(generic(i+1,rem-k,(target+144-k*h[i])%12,v))return true;
        }
        return false;
    }
};
void halves(vector<Half>& v,Half& x,int j,int s){
    if(j==6){if(!s)v.push_back(x);return;}
    for(int k=max(0,s-6*(5-j));k<=min(6,s);k++){
        x[j]=k;halves(v,x,j+1,s-k);
    }
}
Half perm(const Half& x,int t,bool odd){
    int u=units[t/6],b=t%6;Half y;
    for(int i=0;i<6;i++)y[i]=x[(u*i+b+odd*((u-1)/2))%6];
    return y;
}
Vec halfdp(const Half& x,bool heavy){
    Vec d{};d[0]=1;
    for(int i=0;i<6;i++)for(int j=0;j<x[i];j++)
        for(int k=12;k>0;k--)for(int r=0;r<6;r++)
            d[6*k+(r+i)%6]+=d[6*(k-1)+r];
    if(!heavy)return d;
    Vec a{};
    for(int l=0;l<=12;l++)for(int h=0;h<6;h++)for(int r=0;r<6;r++){
        int z=2*(r+h)+l;
        a[6*l+h]+=d[6*(12-l)+r]*(12*(z%4==0)-3*(z%2==0)-1)*(4*(z%3==0)-1);
    }
    return a;
}
vector<Row> profiles(){
    vector<Row> out;
    for(int H=13;H<=25;H++){
        vector<Half>A,B;Half tmp{};halves(A,tmp,0,H);halves(B,tmp,0,25-H);
        vector<Vec> db;for(auto& b:B)db.push_back(halfdp(b,false));
        map<unsigned,vector<int>> wins;
        for(auto& a:A){
            unsigned mask=0;bool ok=true;
            for(int t=0;t<24;t++){
                auto p=perm(a,t,false);if(p>a){ok=false;break;}if(p==a)mask|=1u<<t;
            }
            if(!ok)continue;
            if(!wins.count(mask)){
                auto& w=wins[mask];
                for(int j=0;j<int(B.size());j++){
                    bool win=true;
                    for(int t=0;t<24;t++)if((mask>>t&1)&&perm(B[j],t,true)>B[j]){win=false;break;}
                    if(win)w.push_back(j);
                }
            }
            Vec wa=halfdp(a,true);Row c;for(int i=0;i<6;i++)c[2*i]=a[i];
            for(int j:wins[mask]){
                int s=0;for(int i=0;i<78;i++)s+=wa[i]*db[j][i];
                if(s>0)continue;
                for(int i=0;i<6;i++)c[2*i+1]=B[j][i];
                if(!Order(c).generic(0,12,0,{2,3,5,11}))out.push_back(c);
            }
        }
    }
    assert(out.size()==213);sort(out.begin(),out.end());
    ofstream f("profiles",ios::binary);
    for(auto& r:out)for(int j=0;j<12;j+=2)f.put(char(16*r[j]+r[j+1]));
    return out;
}

struct Opt{
    array<int,4> c;
    int width[7][4],image[12][32];
};
vector<Opt> opts[7];
void options(){
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)
    for(int c=0;c<4;c++)for(int d=0;d<4;d++){
        int n=a+b+c+d;if(n>6)continue;
        Opt o{};o.c={a,b,c,d};
        for(auto& v:o.width)fill(v,v+4,-1);
        for(int i=0;i<=a;i++)for(int j=0;j<=b;j++)
        for(int k=0;k<=c;k++)for(int l=0;l<=d;l++){
            int& w=o.width[i+j+k+l][(j+2*k+3*l)%4];
            w=max(w,min(2,i*(a-i)+j*(b-j)+k*(c-k)+l*(d-l)));
        }
        opts[n].push_back(o);
    }
    for(auto& v:opts)for(auto& o:v)for(int y=0;y<12;y++)for(int t=0;t<32;t++){
        int u=1+2*(t/16),a=t/4%4,b=t%4;array<int,4> p;
        for(int r=0;r<4;r++)p[(u*r+a*y+b)%4]=o.c[r];
        auto it=find_if(v.begin(),v.end(),[&](const Opt& q){return q.c==p;});
        assert(it!=v.end());o.image[y][t]=it-v.begin();
    }
}
// Bits 16*r+y represent the pair (y mod 12, r mod 4).
constexpr U REP=0x0001000100010001ULL, VALID=4095*REP;
U ry(U v,int j){
    U low=((U(1)<<j)-1)*REP;
    return ((v<<j)&(VALID^low))|((v>>(12-j))&low);
}
U rx(U v,int r){return r?((v<<(16*r))|(v>>(64-16*r))):v;}
struct DP{U b[13][3]{};};
using Clock=chrono::steady_clock;
auto deadline=Clock::now();
struct Search:Order{
    U tail[13]{},nodes=0,surv=0,orbits=0,covered=0,cap;
    int need[13][13]{},mass[13]{},choice[12]{},first[12]{};
    bool stopped=false;
    Search(const Row& r,U limit):Order(r),cap(limit){
        tail[n]=1;
        for(int i=n-1;i>=0;i--)tail[i]=tail[i+1]*opts[c[i]].size();
        for(int i=0;i<=n;i++)for(int k=0;k<=12;k++)for(int y=0;y<12;y++)
            if(suf[i][12-k]>>((12-y)%12)&1)need[i][k]|=1<<y;
        for(int i=0;i<n;i++)mass[i+1]=mass[i]+c[i];
    }
    bool forced(const DP& d,int i){
        if(d.b[12][2]&1)return true;
        for(int k=0;k<=min(12,mass[i]);k++){
            U b=d.b[k][2];b&=b>>32;b&=b>>16;
            if(b&need[i][k])return true;
        }
        return false;
    }
    DP step(const DP& d,int i,const Opt& o){
        DP e;
        for(int j=0;j<=c[i];j++){
            int sh=(j*h[i])%12;
            for(int k=0;k<=min(12-j,mass[i]);k++){
                U x[3];for(int t=0;t<3;t++)x[t]=ry(d.b[k][t],sh);
                for(int r=0;r<4;r++){
                    int w=o.width[j][r];if(w<0)continue;
                    for(int t=0;t<3;t++)e.b[k+j][t]|=rx(x[max(0,t-w)],r);
                }
            }
        }
        return e;
    }
    void dfs(int i,uint32_t stab,const DP& d){
        if(stopped)return;
        nodes++;
        if(nodes>cap||((nodes&4095)==0&&Clock::now()>deadline)){stopped=true;return;}
        U orbit=32/__builtin_popcount(stab);
        if(forced(d,i)){covered+=orbit*tail[i];return;}
        if(i==n){
            if(!orbits)copy(choice,choice+n,first);
            orbits++;surv+=orbit;covered+=orbit;return;
        }
        auto& v=opts[c[i]];
        for(int j=0;j<int(v.size())&&!stopped;j++){
            uint32_t m=0;bool win=true;
            for(uint32_t q=stab;q;q&=q-1){
                int t=__builtin_ctz(q),p=v[j].image[h[i]][t];
                if(p>j){win=false;break;}if(p==j)m|=uint32_t(1)<<t;
            }
            if(!win)continue;
            choice[i]=j;
            auto next=step(d,i,v[j]);dfs(i+1,m,next);
        }
    }
    void run(){
        DP init;init.b[0][0]=1;dfs(0,UINT32_MAX,init);
        assert(stopped||covered==tail[0]);
    }
};
int main(){
    bounds();options();auto p=profiles();
    deadline=Clock::now()+chrono::seconds(125);
    vector<int> groups[7];for(int j=0;j<int(p.size());j++)
        groups[*max_element(p[j].begin(),p[j].end())].push_back(j);
    int completed[7]{},attempted[7]{};
    U nodes[7]{},survs[7]{},orbits[7]{},raw[7]{};
    for(int l=0;l<123;l++)for(int m=4;m<=6;m++){
        if(l>=int(groups[m].size())||Clock::now()>deadline)continue;
        int j=groups[m][l];Search q(p[j],250000);q.run();attempted[m]++;
        if(l<2){
            cout<<"profile "<<j<<" ";for(int x:p[j])cout<<x;
            cout<<" complete="<<!q.stopped<<" nodes="<<q.nodes<<" orbit survivors="<<q.orbits;
            if(q.orbits){
                cout<<" sample cells (y:counts):";
                for(int i=0;i<q.n;i++){
                    cout<<" "<<q.h[i]<<":";for(int x:opts[q.c[i]][q.first[i]].c)cout<<x;
                }
            }
            cout<<endl;
        }
        if(!q.stopped){
            completed[m]++;raw[m]+=q.tail[0];survs[m]+=q.surv;
            orbits[m]+=q.orbits;nodes[m]+=q.nodes;
        }
    }
    for(int m=4;m<=6;m++)cout<<"max="<<m<<" attempted/completed="<<attempted[m]<<"/"
        <<completed[m]<<" completed-only: raw refinements="<<raw[m]<<" nodes="<<nodes[m]
        <<" surviving labeled refinements="<<survs[m]<<" orbits="<<orbits[m]<<endl;
}
'''
with tempfile.TemporaryDirectory() as folder:
    w = Path(folder)
    (w/"s.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++") or "c++"
    subprocess.run([cc,"-std=c++17","-O3","s.cpp","-o","s"],cwd=w,check=True)
    subprocess.run(["./s"],cwd=w,check=True)
    blob = zlib.compress((w/"profiles").read_bytes(),9)
    print("All 213 profiles, in index order (zlib, base85):",base64.b85encode(blob).decode())
```
