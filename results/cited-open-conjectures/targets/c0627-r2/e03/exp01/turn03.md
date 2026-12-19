```python
from pathlib import Path
import shutil
import subprocess
import tempfile

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using B=uint8_t;
using V=array<int,5>;
using U=unsigned __int128;
const int pw[]={1,3,9,27,81};
B dg[243][5],wt[243],ad[243][243],ng[243],pre[243],stepj[243],dot3[243][243];
alignas(64) uint32_t bits[243][256];
vector<array<B,243>> perms;
vector<int> dirs[6];
string dec(U x){if(!x)return "0";string s;while(x){s+=char('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;}
void init(){
    for(int x=0;x<243;x++)for(int j=0;j<5;j++){
        int d=x/pw[j]%3;dg[x][j]=d;wt[x]+=d;ng[x]+=((3-d)%3)*pw[j];
        if(d){pre[x]=x-pw[j];stepj[x]=j;}
    }
    for(int x=0;x<243;x++){
        if(x&&x<ng[x])dirs[count_if(dg[x],dg[x]+5,[](int t){return t!=0;})].push_back(x);
        for(int y=0;y<243;y++){
            int z=0,d=0;
            for(int j=0;j<5;j++){z+=(dg[x][j]+dg[y][j])%3*pw[j];d+=dg[x][j]*dg[y][j];}
            ad[x][y]=z;dot3[x][y]=d%3;bits[x][y]=1u<<wt[z];
        }
    }
    V p={0,1,2,3,4};
    do{
        array<B,243> pi{};
        for(int x=0;x<243;x++)for(int j=0;j<5;j++)pi[x]+=dg[x][p[j]]*pw[j];
        perms.push_back(pi);
    }while(next_permutation(p.begin(),p.end()));
    assert(dirs[1].size()==5&&dirs[2].size()==20&&dirs[5].size()==16);
}
bool independent(const V& f){
    int a[5][5];
    for(int i=0;i<5;i++)for(int j=0;j<5;j++)a[i][j]=dg[f[j]][i];
    for(int j=0;j<5;j++){
        int i=j;while(i<5&&!a[i][j])i++;if(i==5)return false;
        for(int k=j;k<5;k++)swap(a[i][k],a[j][k]);
        for(i=j+1;i<5;i++)if(a[i][j]){
            int m=a[i][j]*a[j][j]%3;
            for(int k=j;k<5;k++)a[i][k]=(a[i][k]+6-m*a[j][k])%3;
        }
    }
    return true;
}
uint64_t orbs=0,ordered=0,no14orb=0,no14ord=0,singles=0,singleord=0;
uint64_t closed[6]={},projected[6]={},unresolved=0,unord=0,gammas=0,maxprod=0;
U singlelifts=0,unupper=0;
void lifts(const V& f,int mult,const B* n){
    alignas(64) uint32_t mask[256]={};
    for(int v=0;v<243;v++){
        auto ptr=bits[n[v]];int shift=wt[v];
        for(int b=0;b<256;b++)mask[b]|=ptr[b]<<shift;
    }
    struct Filt{int carry;uint32_t target;};
    auto filter=[&](int u){
        int carry=0,lo=wt[u]+wt[n[u]];
        for(int i=0;i<5;i++){
            int s=0;for(int j=0;j<5;j++)s+=dg[f[j]][i]*dg[u][j];
            carry+=((45-s)%9/3)*pw[i];
        }
        uint32_t tar=0;
        for(int L:{44,45})if((L-lo)%3==0)tar|=1u<<((L-lo)/3);
        return Filt{carry,tar};
    };
    // gamma = (1,1,1,1,1) A; thus wt(Au) = gamma.u modulo 3.
    array<B,243> live;
    for(int i=0;i<243;i++)live[i]=i;
    int nl=243;
    uint64_t product=1;
    for(int supp=1;supp<=5;supp++){
        for(int u:dirs[supp]){
            auto h=filter(u),g=filter(ng[u]);
            int allowed=0,miss=0;
            for(int z=0;z<243;z++){
                if((mask[ad[h.carry][ng[z]]]&h.target)||(mask[ad[g.carry][z]]&g.target))continue;
                miss++;allowed|=1<<(wt[z]%3);
            }
            if(!miss){closed[supp]++;return;}
            if(supp==1)product*=miss;
            if(allowed!=7){
                int k=0;
                for(int i=0;i<nl;i++){
                    int gamma=live[i];
                    if((allowed>>dot3[u][gamma])&1)live[k++]=gamma;
                }
                nl=k;
                if(!nl){assert(supp>=2);projected[supp]++;return;}
            }
        }
        if(supp==1){singles++;singleord+=mult;singlelifts+=U(mult)*product;maxprod=max(product,maxprod);}
    }
    unresolved++;unord+=mult;gammas+=nl;unupper+=U(mult)*product;
    if(unresolved<=12){
        cout<<"unresolved f:";for(int x:f)cout<<' '<<x;
        cout<<" multiplicity "<<mult<<" singleton product "<<product<<" viable gamma "<<nl<<'\n';
    }
}
int main(){
    init();
    for(int R=1;R<243;R++){
        if(!is_sorted(dg[R],dg[R]+5)||wt[R]==5)continue;
        vector<int> h;for(int i=0;i<120;i++)if(perms[i][R]==R)h.push_back(i);
        B low[243]={},ok[243]={},pairOK[243][243]={};
        vector<int> cols;
        for(int x=1;x<243;x++){
            low[x]=x;for(int i:h)low[x]=min(low[x],perms[i][x]);
            if(wt[ad[R][x]]==6||wt[ad[R][ng[x]]]==7)continue;
            ok[x]=1;cols.push_back(x);
        }
        for(int x:cols)for(int y:cols)if(x<y&&ng[x]!=y){
            bool good=true;
            for(int i=1;i<=2;i++)for(int j=1;j<=2;j++)
                if(wt[ad[ad[R][i==1?x:ng[x]]][j==1?y:ng[y]]]==5+i+j)good=false;
            pairOK[x][y]=good;
        }
        for(int a:cols)if(low[a]==a)for(int b:cols)if(low[b]>=a&&pairOK[a][b])
        for(int c:cols)if(low[c]>=a&&pairOK[a][c]&&pairOK[b][c]){
            int abc=ad[ad[a][b]][c];
            for(int d:cols)if(low[d]>=a&&pairOK[a][d]&&pairOK[b][d]&&pairOK[c][d]){
                int e=ad[R][ng[ad[abc][d]]];
                if(!ok[e]||low[e]<a||!pairOK[a][e]||!pairOK[b][e]||!pairOK[c][e]||!pairOK[d][e])continue;
                V f={a,b,c,d,e};
                B n[243]={},nc[5]={ng[a],ng[b],ng[c],ng[d],ng[e]};
                bool h14=false,h15=false;
                for(int t=1;t<243;t++){
                    n[t]=ad[n[pre[t]]][nc[stepj[t]]];
                    int L=wt[t]+wt[n[t]];
                    if(L==15){h15=true;break;}if(L==14)h14=true;
                }
                if(h15||!independent(f))continue;
                int stab=0;bool canon=true;
                for(int i:h){
                    V g;for(int j=0;j<5;j++)g[j]=perms[i][f[j]];
                    sort(g.begin(),g.end());
                    if(g<f){canon=false;break;}if(g==f)stab++;
                }
                if(!canon)continue;
                assert(stab&&14400%stab==0);
                int mult=14400/stab;orbs++;ordered+=mult;
                if(!h14){no14orb++;no14ord+=mult;}
                lifts(f,mult,n);
            }
        }
    }
    assert(orbs==264920&&ordered==3717148320ULL&&no14orb==13&&no14ord==68400);
    uint64_t accounted=unresolved;
    cout<<"No-15 reduction orbits / ordered: "<<orbs<<" / "<<ordered
        <<"\nNo-14-or-15 orbits / ordered: "<<no14orb<<" / "<<no14ord
        <<"\nSurvived all singleton trials: orbits "<<singles<<", ordered reductions "<<singleord
        <<", exact ordered lifts "<<dec(singlelifts)<<", max per representative "<<maxprod
        <<"\nTotal ordered lifts over no-15 reductions: "<<dec(U(ordered)*847288609443ULL)<<'\n';
    for(int s=1;s<=5;s++){
        cout<<"Support "<<s<<" closed by universal direction / projected incompatibility: "
            <<closed[s]<<" / "<<projected[s]<<'\n';
        accounted+=closed[s]+projected[s];
    }
    assert(accounted==orbs);
    cout<<"Unresolved orbits / ordered reductions / viable gamma cases: "<<unresolved<<" / "
        <<unord<<" / "<<gammas<<"\nSingleton-only upper bound on unresolved ordered lifts: "<<dec(unupper)<<'\n';
}
'''
with tempfile.TemporaryDirectory(prefix="egz27_") as tmp:
    p = Path(tmp)
    (p / "test.cpp").write_text(src)
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc, "-O3", "-march=native", "-std=c++17", str(p/"test.cpp"), "-o", str(p/"test")], check=True)
    subprocess.run([str(p/"test")], check=True, timeout=282)
```
