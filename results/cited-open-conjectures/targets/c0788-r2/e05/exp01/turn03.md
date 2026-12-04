```python
import base64
import os
import shutil
import subprocess
import tempfile
import zlib
from pathlib import Path

# Rebuild the profiles and consume them in the same run; no cross-turn files.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using Half=array<uint8_t,6>;
using Row=array<uint8_t,12>;
using Vec=array<int,78>;
constexpr int ds[]={1,2,3,4,6}, mult[]={12,3,4,3,1}, divs[]={2,3,4,6,12};
auto starttime=chrono::steady_clock::now();
int sec(){return chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now()-starttime).count();}

void halves(vector<Half>& v,Half& x,int j,int s){
    if(j==6){if(!s)v.push_back(x);return;}
    for(int k=max(0,s-12*(5-j));k<=min(12,s);k++){
        x[j]=k;halves(v,x,j+1,s-k);
    }
}
Half perm(const Half& x,int t,bool odd){
    int u=(int[]){1,5,7,11}[t/6], b=t%6;
    Half y;
    for(int i=0;i<6;i++)y[i]=x[(u*i+b+odd*((u-1)/2))%6];
    return y;
}
Vec halfdp(const Half& x,bool heavy){
    Vec d{}; d[0]=1;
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
template<int D> U shape_key(const Row& c){
    constexpr int M=12/D;
    U blocks[D];
    for(int r=0;r<D;r++){
        uint8_t x[M];int sum=0;
        for(int j=0;j<M;j++){x[j]=c[r+D*j];sum+=x[j];}
        sort(x,x+M,greater<uint8_t>());
        U b=sum;for(auto a:x)b=(b<<4)|a;
        blocks[r]=b;
    }
    sort(blocks,blocks+D,greater<U>());
    U k=0;for(U b:blocks)k=(k<<(4*M))|(b&((U(1)<<(4*M))-1));
    return k;
}
struct Shape{
    Row pre{},lim{};
    array<int,6> totals{};
    U key=0;
    int best=0,lo=0;
    bool queried=false;
};
Shape decode(U k,int d,int score){
    Shape s;Row c;
    for(int i=11;i>=0;i--){c[i]=k&15;k>>=4;}
    int m=12/d;
    for(int r=0;r<d;r++){
        int p=0;
        for(int j=0;j<m;j++){
            p+=c[m*r+j];s.pre[m*r+j]=p;
            for(int i=0;i<m;i++)s.lim[m*r+j]+=min<int>(c[m*r+i],d*(j+1));
        }
        s.totals[r]=p;s.key=(s.key<<5)|p;
    }
    s.best=score;return s;
}
struct Table{
    unordered_map<U,int> ids;
    vector<Shape> shapes;
    unordered_map<U,vector<int>> buckets;
} tab[5];
struct Candidate{Row c;int score;array<int,5> id;};
vector<Candidate> cand;
int seen=0,neg=0,equal0=0,least=0;
void record(const Row& c,int score){
    seen++;neg+=score<0;equal0+=score==0;least=min(least,score);
    U keys[]={shape_key<1>(c),shape_key<2>(c),shape_key<3>(c),shape_key<4>(c),shape_key<6>(c)};
    Candidate v{c,score,{}};
    for(int t=0;t<5;t++){
        auto& T=tab[t];
        auto [it,added]=T.ids.emplace(keys[t],int(T.shapes.size()));
        int j=it->second;
        if(added)T.shapes.push_back(decode(keys[t],ds[t],score));
        else T.shapes[j].best=min(T.shapes[j].best,score);
        v.id[t]=j;
    }
    if(score<=0)cand.push_back(v);
}
void profiles(){
    for(int H=13;H<=25;H++){
        vector<Half>A,B;Half tmp{};halves(A,tmp,0,H);halves(B,tmp,0,25-H);
        vector<Vec> db;for(auto& b:B)db.push_back(halfdp(b,false));
        map<unsigned,vector<int>> winners;
        for(auto& a:A){
            unsigned mask=0;bool ok=true;
            for(int t=0;t<24;t++){
                auto p=perm(a,t,false);
                if(p>a){ok=false;break;}if(p==a)mask|=1u<<t;
            }
            if(!ok)continue;
            if(!winners.count(mask)){
                auto& w=winners[mask];
                for(int j=0;j<(int)B.size();j++){
                    bool win=true;
                    for(int t=0;t<24;t++)if((mask>>t&1)&&perm(B[j],t,true)>B[j]){win=false;break;}
                    if(win)w.push_back(j);
                }
            }
            Vec wa=halfdp(a,true);
            Row c;for(int i=0;i<6;i++)c[2*i]=a[i];
            for(int j:winners[mask]){
                int s=0;for(int i=0;i<78;i++)s+=wa[i]*db[j][i];
                for(int i=0;i<6;i++)c[2*i+1]=B[j][i];
                record(c,s);
            }
        }
        if(H==13||H==19||H==25)cout<<"H="<<H<<" classes="<<seen<<" time="<<sec()<<endl;
    }
    assert(seen==12299848&&neg==150206&&equal0==1&&least==-23710104);
}
bool matching(const array<int,6>& e,int d,int i,int used){
    if(i==d)return true;
    int a=e[i]&~used;
    while(a){int bit=a&-a;if(matching(e,d,i+1,used|bit))return true;a-=bit;}
    return false;
}
bool compat(const Shape& a,const Shape& b,int d){
    int m=12/d;array<int,6> edges{};
    for(int i=0;i<d;i++){
        for(int j=0;j<d;j++)if(a.totals[i]==b.totals[j]){
            bool ok=true;
            for(int k=0;k<m-1;k++)if(b.pre[j*m+k]>a.lim[i*m+k]){ok=false;break;}
            if(ok)edges[i]|=1<<j;
        }
        if(!edges[i])return false;
    }
    return matching(edges,d,0,0);
}
int bound(int t,int id){
    auto& T=tab[t];auto& q=T.shapes[id];
    if(!q.queried){
        bool found=false;
        for(int i:T.buckets.at(q.key))if(compat(q,T.shapes[i],ds[t])){
            q.lo=T.shapes[i].best;found=true;break;
        }
        assert(found);q.queried=true;
    }
    return q.lo;
}

// Supplement the partner bound with profile-only certificates before branching.
// mn[c][k][t] is the minimum, over all actual c-subsets of C12,
// of |projection of Sigma_k to C_divs[t]| - 1.
using W=array<int,5>;
W mn[13][13];
int rot(int m,int h){h%=12;return ((m<<h)|(m>>(12-h)))&4095;}
void rowbounds(){
    static int dp[4096][13];dp[0][0]=1;
    for(auto& a:mn)for(auto& b:a)b.fill(12);
    for(int mask=0;mask<4096;mask++){
        int c=__builtin_popcount(unsigned(mask));
        if(mask){
            int h=__builtin_ctz(unsigned(mask)),p=mask&(mask-1);
            for(int k=0;k<=c;k++)dp[mask][k]=dp[p][k]|(k?rot(dp[p][k-1],h):0);
        }
        for(int k=0;k<=c;k++)for(int t=0;t<5;t++){
            int q=0;
            for(int h=0;h<12;h++)if(dp[mask][k]>>h&1)q|=1<<(h%divs[t]);
            mn[c][k][t]=min(mn[c][k][t],__builtin_popcount(unsigned(q))-1);
        }
    }
}
struct RowTest{
    int n=0,c[12]{},h[12]{},suf[13][13]{};
    W upper[13]{};
    bool dfs(int i,int rem,int target,W need){
        if(!(suf[i][rem]>>target&1))return false;
        bool done=true;
        for(int t=0;t<5;t++){
            if(need[t]>upper[i][t])return false;
            done&=need[t]<=0;
        }
        if(done)return true;
        if(i==n)return false;
        int a=c[i];
        for(int j=0;j<=a;j++){
            int k=(a/2+j)%(a+1);
            if(k>rem)continue;
            W v=need;for(int t=0;t<5;t++)v[t]-=mn[a][k][t];
            if(dfs(i+1,rem-k,(target+144-k*h[i])%12,v))return true;
        }
        return false;
    }
    bool check(const Row& p){
        vector<pair<int,int>> pairs;
        for(int i=0;i<12;i++)if(p[i])pairs.push_back({p[i],i});
        sort(pairs.rbegin(),pairs.rend());n=pairs.size();
        suf[n][0]=1;
        for(int i=n-1;i>=0;i--){
            c[i]=pairs[i].first;h[i]=pairs[i].second;
            for(int j=0;j<=12;j++)for(int k=0;k<=min(j,c[i]);k++)
                suf[i][j]|=rot(suf[i+1][j-k],k*h[i]);
            for(int t=0;t<5;t++){
                int m=0;for(int k=0;k<=c[i];k++)m=max(m,mn[c[i]][k][t]);
                upper[i][t]=upper[i+1][t]+m;
            }
        }
        return dfs(0,12,0,{1,2,3,5,11});
    }
};
int main(){
    profiles();rowbounds();
    for(auto& T:tab){
        for(int i=0;i<(int)T.shapes.size();i++)T.buckets[T.shapes[i].key].push_back(i);
        for(auto& kv:T.buckets)sort(kv.second.begin(),kv.second.end(),[&](int a,int b){
            return T.shapes[a].best<T.shapes[b].best;
        });
    }
    int relaxed=0,kept=0,kept0=0,left=0,left0=0;
    array<int,13> hist{},hist2{};
    ofstream out("remaining",ios::binary);
    for(auto& v:cand){
        int64_t lb=v.score,weak=v.score;
        for(int t=0;t<5;t++){
            int b=bound(t,v.id[t]);
            weak+=int64_t(mult[t])*b;
            lb+=int64_t(mult[t])*max(v.score,b);
        }
        relaxed+=weak<=0;
        if(lb>0)continue;
        kept++;kept0+=!v.score;
        int m=*max_element(v.c.begin(),v.c.end());hist[m]++;
        RowTest check;
        if(check.check(v.c))continue;
        left++;left0+=!v.score;hist2[m]++;
        for(int i=0;i<6;i++)out.put(char(v.c[2*i]*16+v.c[2*i+1]));
    }
    cout<<"Partner survivors relaxed / minimum / of which zero: "<<relaxed<<" "<<kept<<" "<<kept0<<endl;
    cout<<"After universal row-occupancy certificate: "<<left<<" (zero: "<<left0<<")"<<endl;
    for(int i=0;i<13;i++)if(hist[i])cout<<"max row "<<i<<" before/after "<<hist[i]<<" "<<hist2[i]<<endl;
    cout<<"Seconds: "<<sec()<<endl;
}
'''
src = src.replace('int u=(int[]){1,5,7,11}[t/6], b=t%6;',
                  'constexpr int units[]={1,5,7,11};int u=units[t/6], b=t%6;')
with tempfile.TemporaryDirectory(prefix="harborth12_") as folder:
    w = Path(folder)
    (w/"s.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++") or "c++"
    subprocess.run([cc,"-std=c++17","-O3","s.cpp","-o","s"],cwd=w,check=True)
    subprocess.run(["./s"],cwd=w,check=True)
    blob = zlib.compress((w/"remaining").read_bytes(),9)
    print("Compressed survivor bytes:",len(blob))
    if len(blob)<=1800:
        print("Survivor payload:",base64.b85encode(blob).decode())
```
