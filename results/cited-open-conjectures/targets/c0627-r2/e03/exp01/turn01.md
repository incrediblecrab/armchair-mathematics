```python
import os, shutil, subprocess, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="egz27_")).resolve()
print("Work directory:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using B = unsigned char;
using V = array<int,5>;
B addv[243][243], negv[243], wt[243], dig[243][5], pred[243], stepj[243];
const int pw[5]={1,3,9,27,81};
int code(const V& x){int s=0;for(int j=0;j<5;j++)s+=pw[j]*x[j];return s;}
bool independent(const V& c){
    int a[5][5];
    for(int i=0;i<5;i++)for(int j=0;j<5;j++)a[i][j]=dig[c[j]][i];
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
int main(int argc,char**argv){
    ofstream out(argv[1]);
    for(int x=0;x<243;x++)for(int j=0;j<5;j++){
        dig[x][j]=x/pw[j]%3;wt[x]+=dig[x][j];
        if(dig[x][j]){pred[x]=x-pw[j];stepj[x]=j;}
    }
    for(int x=0;x<243;x++)for(int y=0;y<243;y++){
        V t;for(int j=0;j<5;j++)t[j]=(dig[x][j]+dig[y][j])%3;
        addv[x][y]=code(t);if(!code(t))negv[x]=y;
    }
    vector<array<B,243>> perms; V p={0,1,2,3,4};
    do{
        array<B,243> pi;
        for(int x=0;x<243;x++){V t;for(int j=0;j<5;j++)t[j]=dig[x][p[j]];pi[x]=code(t);}
        perms.push_back(pi);
    }while(next_permutation(p.begin(),p.end()));
    long long orbs=0,ordered=0,no14orb=0,no14ord=0,checked=0;
    for(int R=1;R<243;R++){
        if(!is_sorted(dig[R],dig[R]+5)||wt[R]==5)continue;
        vector<int> h;for(int i=0;i<120;i++)if(perms[i][R]==R)h.push_back(i);
        B low[243],ok[243]={},pairOK[243][243]={};
        vector<int> cols;
        for(int x=1;x<243;x++){
            low[x]=x;for(int i:h)low[x]=min(low[x],perms[i][x]);
            if(wt[addv[R][x]]==6||wt[addv[R][negv[x]]]==7)continue;
            ok[x]=1;cols.push_back(x);
        }
        for(int x:cols)for(int y:cols)if(x<y && negv[x]!=y){
            bool good=true;
            for(int i=1;i<=2;i++)for(int j=1;j<=2;j++)
                if(wt[addv[addv[R][i==1?x:negv[x]]][j==1?y:negv[y]]]==5+i+j)good=false;
            pairOK[x][y]=good;
        }
        for(int a:cols)if(low[a]==a)for(int b:cols)if(low[b]>=a&&pairOK[a][b])
        for(int c:cols)if(low[c]>=a&&pairOK[a][c]&&pairOK[b][c]){
            int abc=addv[addv[a][b]][c];
            for(int d:cols)if(low[d]>=a&&pairOK[a][d]&&pairOK[b][d]&&pairOK[c][d]){
                int e=addv[R][negv[addv[abc][d]]];
                if(!ok[e]||low[e]<a||!pairOK[a][e]||!pairOK[b][e]||!pairOK[c][e]||!pairOK[d][e])continue;
                V f={a,b,c,d,e};
                B sums[243]={},n[5]={negv[a],negv[b],negv[c],negv[d],negv[e]};
                bool hit14=false,hit15=false;
                for(int t=1;t<243;t++){
                    sums[t]=addv[sums[pred[t]]][n[stepj[t]]];
                    int L=wt[t]+wt[sums[t]];
                    if(L==15){hit15=true;break;} if(L==14)hit14=true;
                }
                checked++;
                if(hit15||!independent(f))continue;
                int stab=0;bool canon=true;
                for(int i:h){
                    V g;for(int j=0;j<5;j++)g[j]=perms[i][f[j]];
                    sort(g.begin(),g.end());
                    if(g<f){canon=false;break;}if(g==f)stab++;
                }
                if(!canon)continue;
                assert(stab && 14400%stab==0);
                int mult=14400/stab;orbs++;ordered+=mult;
                if(!hit14){no14orb++;no14ord+=mult;}
                for(int x:f)out<<x<<' ';
                out<<mult<<' '<<int(hit14)<<'\n';
            }
        }
    }
    out.close();
    cout<<"no15 orbits / ordered: "<<orbs<<" / "<<ordered
        <<"\nno14 and no15 orbits / ordered: "<<no14orb<<" / "<<no14ord
        <<"\nfull ternary length scans after prefix pruning (including early exits): "<<checked<<'\n';
    assert(no14orb==13 && no14ord==68400);
}
'''
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if compiler is None:
    print("No C++ compiler; use a NumPy prefix search.")
else:
    (work / "bases.cpp").write_text(src)
    subprocess.run([compiler, "-O3", "-std=c++17", str(work/"bases.cpp"), "-o", str(work/"bases")], check=True)
    subprocess.run([str(work/"bases"), str(work/"reps.txt")], check=True, timeout=275)
    print("Representative format: five column codes (least-significant ternary digit = row 1), orbit size, hit14.")
```
