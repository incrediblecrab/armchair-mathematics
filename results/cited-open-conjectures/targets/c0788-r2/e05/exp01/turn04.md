```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# Test a necessary condition on whole families of mod-4 refinements at once.
# Search a superset of turn 3's 7,812 survivors: every nonpositive affine
# class with maximum row <= 6, without requiring the partner-score bound.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Half=array<int,6>; using Row=array<int,12>; using Vec=array<int,78>;
constexpr int ds[]={3,4,6,12};
int mn[2][7][7][4];
int rot(int m,int h){h%=12;return ((m<<h)|(m>>(12-h)))&4095;}
int pop(int x){return __builtin_popcount(unsigned(x));}

void bounds(){
    static int dp[4096][7];dp[0][0]=1;
    for(auto& a:mn)for(auto& b:a)for(auto& c:b)fill(c,c+4,12);
    for(int mask=0;mask<4096;mask++){
        int n=pop(mask);if(n>6)continue;
        if(mask){
            int p=mask&(mask-1),h=__builtin_ctz(unsigned(mask));
            for(int k=0;k<=n;k++)dp[mask][k]=dp[p][k]|(k?rot(dp[p][k-1],h):0);
        }
        bool hom=!(mask&0x555)||!(mask&0xaaa);
        for(int k=0;k<=n;k++)for(int t=0;t<4;t++){
            int q=0;
            for(int h=0;h<12;h++)if(dp[mask][k]>>h&1)q|=1<<(h%ds[t]);
            for(int b=0;b<=hom;b++)mn[b][n][k][t]=min(mn[b][n][k][t],pop(q)-1);
        }
    }
}

struct Test{
    int n=0,c[12]{},h[12]{},suffix[13][13]{},hom=0;
    int basis[24]{},rank=0;
    bool impossible=false;
    // The first 12 variables represent a row's common parity if homogeneous.
    // The next 12 represent the parity of the sum of its entire row.
    void eq(int x,int rhs){
        x|=rhs<<24;
        while(x&0xffffff){
            int j=__builtin_ctz(unsigned(x));
            if(!basis[j]){basis[j]=x;rank++;return;}
            x^=basis[j];
        }
        if(x)impossible=true;
    }
    void require(int partial,int expr){
        for(int u=partial&~hom;u;u&=u-1){
            int i=__builtin_ctz(unsigned(u));
            eq((1<<(12+i))^((c[i]&1)<<i),0);
        }
        hom|=partial;
        eq(expr,1);
    }
    int old=0,upper[13][4]{};
    using W=array<int,4>;
    void dfs(int i,int rem,int target,int partial,int expr,W width,bool allhom){
        if(impossible||!(suffix[i][rem]>>target&1))return;
        // Generic certificate: all stabilizer indices other than 1,2
        // are excluded by Kneser. If all partial rows are already known
        // homogeneous, work inside their sum's parity coset (a copy of C6).
        bool general=true,inside=allhom;
        for(int t=0;t<4;t++){
            int w=width[t]+upper[i][t],d=ds[t];
            if(w<d-1)general=false;
            if(d%2==0&&w<d/2-1)inside=false;
        }
        if(!general&&!inside)return;
        if(i==n){
            // A proper sumset must miss zero modulo 2. Hence every partial
            // row has constant parity, and this occupancy's total parity is 1.
            require(partial,expr);return;
        }
        int a=c[i],b=(old>>i)&1;
        for(int j=0;j<=a&&!impossible;j++){
            int k=(a/2+j)%(a+1);
            if(k>rem)continue;
            bool mid=k>0&&k<a;
            W v=width;for(int t=0;t<4;t++)v[t]+=mn[b][a][k][t];
            int e=expr;
            if(k==a)e^=1<<(12+i);else if(k&1)e^=1<<i;
            dfs(i+1,rem-k,(target+144-k*h[i])%12,
                partial|(int(mid)<<i),e,v,allhom&&(!mid||b));
        }
    }
    bool rejects(const Row& r){
        vector<pair<int,int>> rows;
        for(int y=0;y<12;y++)if(r[y])rows.push_back({r[y],y});
        sort(rows.rbegin(),rows.rend());n=rows.size();
        suffix[n][0]=1;
        for(int i=n-1;i>=0;i--){
            c[i]=rows[i].first;h[i]=rows[i].second;
            for(int l=0;l<=12;l++)for(int k=0;k<=min(l,c[i]);k++)
                suffix[i][l]|=rot(suffix[i+1][l-k],k*h[i]);
        }
        do{
            old=hom;
            for(int i=n-1;i>=0;i--)for(int t=0;t<4;t++){
                int m=0;
                for(int k=0;k<=c[i];k++)m=max(m,mn[old>>i&1][c[i]][k][t]);
                upper[i][t]=upper[i+1][t]+m;
            }
            dfs(0,12,0,0,0,{0,0,0,0},true);
        }while(!impossible&&old!=hom);
        return impossible;
    }
};

void halves(vector<Half>& v,Half& x,int j,int s){
    if(j==6){if(!s)v.push_back(x);return;}
    for(int k=max(0,s-6*(5-j));k<=min(6,s);k++){
        x[j]=k;halves(v,x,j+1,s-k);
    }
}
Half perm(const Half& x,int t,bool odd){
    constexpr int units[]={1,5,7,11};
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
int main(){
    bounds();int seen[7]{},left[7]{},withhom[7]{};
    map<array<int,3>,int> stats;
    Row example[7]{};
    for(int H=13;H<=25;H++){
        vector<Half>A,B;Half tmp{};halves(A,tmp,0,H);halves(B,tmp,0,25-H);
        vector<Vec> db;for(auto& b:B)db.push_back(halfdp(b,false));
        map<unsigned,vector<int>> winners;
        for(auto& a:A){
            unsigned mask=0;bool ok=true;
            for(int t=0;t<24;t++){
                auto p=perm(a,t,false);if(p>a){ok=false;break;}if(p==a)mask|=1u<<t;
            }
            if(!ok)continue;
            if(!winners.count(mask)){
                auto& w=winners[mask];
                for(int j=0;j<int(B.size());j++){
                    bool win=true;
                    for(int t=0;t<24;t++)if((mask>>t&1)&&perm(B[j],t,true)>B[j]){win=false;break;}
                    if(win)w.push_back(j);
                }
            }
            Vec wa=halfdp(a,true);Row c;for(int i=0;i<6;i++)c[2*i]=a[i];
            for(int j:winners[mask]){
                int s=0;for(int i=0;i<78;i++)s+=wa[i]*db[j][i];
                if(s>0)continue;
                for(int i=0;i<6;i++)c[2*i+1]=B[j][i];
                int m=*max_element(c.begin(),c.end());seen[m]++;
                Test test;
                if(!test.rejects(c)){
                    if(!left[m])example[m]=c;
                    left[m]++;withhom[m]+=test.hom!=0;
                    stats[{m,pop(test.hom),test.rank}]++;
                }
            }
        }
        if(H==13||H==19||H==25)cout<<"H="<<H<<" remaining cumulative "
           <<left[3]<<" "<<left[4]<<" "<<left[5]<<" "<<left[6]<<endl;
    }
    for(int m=0;m<=6;m++)if(seen[m]){
        cout<<"max="<<m<<" nonpositive="<<seen[m]<<" pass parity constraints="<<left[m]
            <<" with some forced homogeneous rows="<<withhom[m];
        if(left[m]){cout<<" example=";for(int x:example[m])cout<<x;}
        cout<<endl;
    }
    for(auto& [key,v]:stats)cout<<"max/homogeneous/rank/count "<<key[0]<<" "<<key[1]<<" "<<key[2]<<" "<<v<<"\n";
}
'''
with tempfile.TemporaryDirectory() as folder:
    w = Path(folder)
    (w/"s.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++") or "c++"
    subprocess.run([cc,"-std=c++17","-O3","s.cpp","-o","s"],cwd=w,check=True)
    subprocess.run(["./s"],cwd=w,check=True)
```
