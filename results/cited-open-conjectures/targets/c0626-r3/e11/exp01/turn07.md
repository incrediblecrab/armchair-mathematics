```python
import subprocess, tempfile
from pathlib import Path

# Independent replay: test all systematic presentations directly, without
# using the 174 orbit representatives or any data from a previous run.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U=uint32_t;
int pw[]={1,3,9,27,81,243,729};
int digit[729][6],wt[729],opp[729],row[4],sy[5][81];
uint16_t plusv[729][729];
U bitwt[729][729];
vector<int> choices,zerores,dirs;
long long pres=0,full40=0,pairsurv=0,badlines=0,torsionpass=0;
U common=(1u<<21)-1;
map<U,int> goodhist;
map<int,int> kernelhist;

void screen(){
    pres++;
    U mask[729]={};
    for(int u=0;u<81;u++){
        const U* b=bitwt[sy[4][u]];
        int sh=wt[u];
        for(int y=0;y<729;y++)mask[y]|=b[y]<<sh;
    }
    assert(!(mask[0]&(1u<<15)));
    U meet[3]={~0u,~0u,~0u},good=0;
    for(int y=0;y<729;y++)meet[wt[y]%3]&=mask[y];
    for(int j=0;j<=20;j++)good|=meet[j%3]&(1u<<j);
    common&=good;goodhist[good]++;
    U lowok=0;
    for(int j=1;j<=20;j+=3)
        if((good>>((40-j)/3))&1)lowok|=1u<<j;
    bool full=true;
    for(int y=0;y<729;y++)
        if(wt[y]%3==1 && !(mask[y]&lowok)){full=false;break;}
    full40+=full;

    // Lift rows as [I | A+3F], fixing a zero-tag baseline A.
    // F(u) ranges over the 243 zero-residue six-tuples.
    int A[4][6],carry[81],need[81];
    for(int i=0;i<4;i++){
        for(int j=0;j<6;j++)A[i][j]=digit[row[i]][j];
        A[i][5]+=(9-(1+wt[row[i]])%9)%9;
    }
    for(int u=0;u<81;u++){
        carry[u]=0;
        for(int j=0;j<6;j++){
            int t=0;for(int i=0;i<4;i++)t+=digit[u][i]*A[i][j];
            assert(t%3==digit[sy[4][u]][j]);
            carry[u]+=pw[j]*(t/3%3);
        }
        int l=wt[u]+wt[sy[4][u]];
        assert(l%3==0);need[u]=(45-l)/3;
    }
    static bool pairgood[81][729];
    for(int u:dirs){
        int m=opp[u];bool any=false;
        for(int f:zerores){
            bool ok=!((mask[plusv[carry[u]][f]]>>need[u])&1)
                && !((mask[plusv[carry[m]][opp[f]]]>>need[m])&1);
            pairgood[u][f]=ok;any|=ok;
        }
        if(!any)return;
    }
    pairsurv++;
    int nleft=0;
    for(int v:zerores)if(v<opp[v] && pairgood[0][v]){
        torsionpass++;
        bool works=true;
        for(int u:dirs)if(u){
            bool any=false;
            for(int f:zerores)if(pairgood[u][f]
                && pairgood[u][plusv[f][v]] && pairgood[u][plusv[f][opp[v]]]){
                    any=true;break;
                }
            if(!any){works=false;break;}
        }
        nleft+=works;
    }
    badlines+=nleft;kernelhist[nleft]++;
}
void gen(int i,array<int,6> prefix){
    if(i==4){screen();return;}
    for(int r:choices){
        bool ok=true;
        for(int j=1;j<6;j++)
            if(prefix[j-1]==prefix[j] && digit[r][j-1]>digit[r][j]){
                ok=false;break;
            }
        if(!ok)continue;
        int n=pw[i];
        for(int u=0;u<n;u++){
            int x=sy[i][u],a=plusv[x][r],b=plusv[x][opp[r]];
            if(wt[u]+1+wt[a]==15 || wt[u]+2+wt[b]==15){ok=false;break;}
            sy[i+1][u]=x;sy[i+1][u+n]=a;sy[i+1][u+2*n]=b;
        }
        if(!ok)continue;
        array<int,6> next;
        for(int j=0;j<6;j++)next[j]=3*prefix[j]+digit[r][j];
        row[i]=r;gen(i+1,next);
    }
}
int main(){
    for(int x=0;x<729;x++){
        for(int j=0;j<6;j++){
            int v=digit[x][j]=x/pw[j]%3;
            wt[x]+=v;opp[x]+=(3-v)%3*pw[j];
        }
        if(wt[x]%3==2)choices.push_back(x);
        if(wt[x]%3==0)zerores.push_back(x);
    }
    dirs.push_back(0);for(int u=1;u<81;u++)if(u<opp[u])dirs.push_back(u);
    for(int x=0;x<729;x++)for(int y=0;y<729;y++){
        int z=0;for(int j=0;j<6;j++)z+=(digit[x][j]+digit[y][j])%3*pw[j];
        plusv[x][y]=z;bitwt[x][y]=1u<<wt[z];
    }
    gen(0,{});
    cout<<"safe systematic presentations "<<pres<<"; universal 40-layer "<<full40
        <<"; survive core +/- test "<<pairsurv<<'\n';
    cout<<"common full ternary weights:";
    for(int j=0;j<=20;j++)if(common>>j&1)cout<<' '<<j;
    cout<<"\nfull-weight profiles (weights : presentations)\n";
    for(auto [g,n]:goodhist){
        for(int j=0;j<=20;j++)if(g>>j&1)cout<<j<<',';
        cout<<" : "<<n<<'\n';
    }
    cout<<"nonzero extra kernel lines passing torsion alone "<<torsionpass
        <<"; passing simultaneous +/- lift test "<<badlines<<'\n';
    for(auto [n,k]:kernelhist)cout<<"presentations with "<<n<<" possible extra lines: "<<k<<'\n';
}
'''
with tempfile.TemporaryDirectory(dir=".") as t:
    p=Path(t).resolve()
    (p/"check.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","check.cpp","-o","check"],cwd=p,check=True)
    subprocess.run([str(p/"check")],cwd=p,check=True,timeout=240)
```
