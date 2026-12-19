```python
from pathlib import Path
from tempfile import mkdtemp
import shutil, subprocess

work = Path(mkdtemp(prefix="egz25_caps_", dir=".")).resolve()
print("workspace", work.name, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using M=__uint128_t;
using V=vector<int>;
using DP=array<M,26>;
const int pw[]={1,3,9,27,81};
int addt[81][81],negv[81],thirdp[81][81],dotp[81][40],nd;
U annih[81],salt[82];
M wrapmask[4][3];
int par[81],axisv[81];
M bit(int x){return M(1)<<x;}
int pc(M x){return __builtin_popcountll(U(x))+__builtin_popcountll(U(x>>64));}
U mix(U x){
    x+=0x9e3779b97f4a7c15ULL;
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
void init(){
    for(int i=0;i<82;i++)salt[i]=mix(i);
    for(int x=0;x<81;x++)for(int y=0;y<81;y++){
        int z=0;
        for(int p: {1,3,9,27})z+=p*((x/p%3+y/p%3)%3);
        addt[x][y]=z;
    }
    for(int x=0;x<81;x++){
        negv[x]=addt[x][x];
        for(int d=0;d<4;d++){
            int t=x/pw[d]%3;
            wrapmask[d][t]|=bit(x);
            if(t){par[x]=x-pw[d];axisv[x]=d;}
        }
    }
    for(int x=0;x<81;x++)for(int y=0;y<81;y++)thirdp[x][y]=negv[addt[x][y]];
    for(int u=1;u<81;u++)if(u<negv[u]){
        for(int x=0;x<81;x++){
            int z=0;
            for(int p: {1,3,9,27})z+=(u/p%3)*(x/p%3);
            dotp[x][nd]=z%3;
            if(z%3==0)annih[x]|=U(1)<<nd;
        }
        nd++;
    }
    assert(nd==40);
}
M shiftset(M v,int x){
    for(int d=0;x;d++,x/=3){
        int p=pw[d];
        if(x%3==1)v=((v&~wrapmask[d][2])<<p)|((v&wrapmask[d][2])>>(2*p));
        if(x%3==2)v=((v&~wrapmask[d][0])>>p)|((v&wrapmask[d][0])<<(2*p));
    }
    return v;
}
void append(DP& dp,int m,int x){
    for(int h=m+1;h>0;--h)dp[h]|=shiftset(dp[h-1],x);
}
struct Cap{
    V s;
    M mask=0;
    array<U,81> color{};
    U key=0;
    Cap(const V& v):s(v){
        int hist[40][3]{};
        for(int x:s){
            mask|=bit(x);
            for(int j=0;j<40;j++)hist[j][dotp[x][j]]++;
        }
        for(int x:s){
            U h=0;
            for(int j=0;j<40;j++)h+=salt[hist[j][dotp[x][j]]];
            color[x]=h;key+=mix(h);
        }
    }
};
// Hashes only reject mismatches. To identify two caps we require the
// actual image of the entire source under an injective affine map.
bool iso(const Cap& a,const Cap& b,int d){
    int f[]={0,1,3,9,27},im[5]{},delta[4]{};
    array<V,5> opt;
    for(int i=0;i<=d;i++){
        for(int y:b.s)if(a.color[f[i]]==b.color[y])opt[i].push_back(y);
        if(opt[i].empty())return false;
    }
    auto rec=[&](auto&& self,int i,U ker,M used)->bool{
        if(i>d){
            int image[81];image[0]=im[0];
            for(int x=1;x<pw[d];x++)image[x]=addt[image[par[x]]][delta[axisv[x]]];
            for(int x:a.s)if(!(b.mask&bit(image[x])))return false;
            return true;
        }
        for(int y:opt[i]){
            if(used&bit(y))continue;
            U k=ker;
            if(i){
                int z=addt[y][negv[im[0]]];delta[i-1]=z;
                k&=annih[z];
                if(__builtin_popcountll(k)!=(pw[4-i]-1)/2)continue;
            }
            im[i]=y;
            if(self(self,i+1,k,used|bit(y)))return true;
        }
        return false;
    };
    return rec(rec,0,(U(1)<<40)-1,0);
}
vector<vector<Cap>> census(int d){
    V f{0};for(int i=0;i<d;i++)f.push_back(pw[i]);
    vector<vector<Cap>> all(d+2);all.back().emplace_back(f);
    for(int n=d+1;;n++){
        vector<Cap> next;unordered_map<U,V> bins;
        for(auto& c:all[n]){
            M no=c.mask;
            for(int x:c.s)for(int y:c.s)no|=bit(thirdp[x][y]);
            for(int x=0;x<pw[d];x++)if(!(no&bit(x))){
                V v=c.s;v.push_back(x);Cap child(v);
                auto& b=bins[child.key];bool old=false;
                for(int id:b)if(iso(child,next[id],d)){old=true;break;}
                if(!old){b.push_back(next.size());next.push_back(move(child));}
            }
        }
        if(next.empty())break;
        all.push_back(move(next));
    }
    return all;
}
int lb[13][13];
long long visited[13];
void small(const Cap& c,int pos,int m,const DP& dp){
    visited[m]++;
    for(int j=0;j<=m;j++)lb[m][j]=min(lb[m][j],pc(dp[j]));
    if(m==12)return;
    for(int i=pos;i<(int)c.s.size();i++){
        DP q=dp;append(q,m,c.s[i]);small(c,i+1,m+1,q);
    }
}
int main(){
    init();
    for(int n=0;n<=12;n++)fill(lb[n],lb[n]+13,82);
    lb[0][0]=1;visited[0]=1;
    ofstream out("caps.txt");
    long long sizes[22]{};
    for(int d=0;d<=4;d++){
        auto caps=census(d);
        cout<<"rank "<<d<<" support-size:orbits";
        for(int n=d+1;n<(int)caps.size();n++){
            cout<<" "<<n<<":"<<caps[n].size();
            sizes[n]+=caps[n].size();
            for(auto& c:caps[n]){
                out<<d<<" "<<n;for(int x:c.s)out<<" "<<x;out<<"\n";
                if(n<=12){
                    DP dp{};dp[0]=1;int m=0;
                    for(int x:c.s)append(dp,m++,x);
                    small(c,0,m,dp);
                }
            }
        }
        cout<<endl;
    }
    out.close();
    ofstream lower("lower.txt");
    for(int n=0;n<=12;n++){
        cout<<"outer layer length "<<n<<" tested "<<visited[n]<<" min slice sizes:";
        for(int j=0;j<=n;j++){
            assert(lb[n][j]==lb[n][n-j]);
            cout<<" "<<lb[n][j];lower<<lb[n][j]<<" ";
        }
        cout<<"\n";lower<<"\n";
    }
    assert(sizes[10]==267);
}
'''
(work / "census.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++")
assert cc, "No C++ compiler available for the cap census"
subprocess.run([cc, "-O3", "-std=c++17", "census.cpp", "-o", "census"],
               cwd=work, check=True, timeout=45)
subprocess.run(["./census"], cwd=work, check=True, timeout=230)
```
