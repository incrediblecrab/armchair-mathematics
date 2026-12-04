```python
import itertools as I, math, subprocess, tempfile, shutil
from collections import Counter
from pathlib import Path

actions=[[sum(((m>>i)&1)<<p[i] for i in range(4)) for m in range(16)] for p in I.permutations(range(4))]
cores=[]
for b in I.combinations_with_replacement(range(16),6):
    if sum(m.bit_count() for m in b)!=10: continue
    orbit={tuple(sorted(a[m] for m in b)) for a in actions}
    if b==min(orbit):
        cores.append((*b,len(orbit)*720//math.prod(math.factorial(k) for k in Counter(b).values())))
assert len(cores)==353 and sum(b[-1] for b in cores)==math.comb(24,10)
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using C=array<int,6>;
int pw[11],negv[6561],pv[6561],tab[81][81];
int add(int x,int y){return tab[x%81][y%81]+81*tab[x/81][y/81];}
int dig(int x,int i){return x/pw[i]%3;}
struct Core{
    vector<int> e,ax;int d,N,h;
    Core(C b){
        for(int i=0;i<4;i++)for(int j=0;j<6;j++)if(b[j]>>i&1)e.push_back(6*i+j);
        int base[10][10]={};
        for(int v=0;v<10;v++){
            auto val=[&](int a){return int(a/6==v || 4+a%6==v);};
            int r[10];for(int i=0;i<10;i++)r[i]=(3+val(e[i])-val(e[0]))%3;
            for(int i=0;i<10;i++)if(r[i]){
                if(base[i][i]){
                    int k=3-r[i];
                    for(int j=i;j<10;j++)r[j]=(r[j]+k*base[i][j])%3;
                }else{
                    int k=r[i];for(int j=i;j<10;j++)base[i][j]=k*r[j]%3;
                    ax.push_back(v);break;
                }
            }
        }
        d=ax.size();N=pw[d];h=max(0,d-5);
    }
    int pack(const int*s,int div){
        int u=0;for(int i=0;i<d;i++)u+=s[ax[i]]/div%3*pw[i];return u;
    }
    vector<char> highzero(){
        vector<vector<int>> z(16);vector<vector<char>> seen(16,vector<char>(N));
        vector<pair<int,int>> starts;
        int s[10]={};
        auto rec=[&](auto&& self,int i,int len)->void{
            if(i==10){
                int v=pack(s,1);
                if(len<=15 && !seen[len][v]){seen[len][v]=1;z[len].push_back(v);}
                if(len%3==0&&!v)starts.emplace_back(15-len/3,pack(s,3));
                return;
            }
            int a=e[i]/6,b=4+e[i]%6;
            for(int t=0;t<=2;t++){self(self,i+1,len+t);s[a]++;s[b]++;}
            s[a]-=3;s[b]-=3;
        };
        rec(rec,0,0);
        vector<char> hit(N);
        for(auto [j,k]:starts)for(int v:z[j])hit[add(k,v)]=1;
        return hit;
    }
    array<int,3> countspaces(){
        auto hit=highzero();int nh=count(hit.begin(),hit.end(),1);
        if(hit[0])return {nh,0,0};
        vector<char> ok(N);vector<int> lines,sel;
        for(int x=1;x<N;x++)if(!hit[x]&&!hit[negv[x]]){
            ok[x]=1;if(dig(x,pv[x])==1)lines.push_back(x);
        }
        int n=0;
        auto rec=[&](auto&& self,const vector<int>&span,int last)->void{
            if((int)sel.size()==h){n++;return;}
            for(int x:lines){
                int p=pv[x];
                if(p<=last || d-1-p<h-1-(int)sel.size())continue;
                bool good=true;
                for(int s:sel)if(dig(s,p))good=false;
                if(!good)continue;
                for(int s:span)if(!ok[add(x,s)]){good=false;break;}
                if(!good)continue;
                if((int)sel.size()+1==h){n++;continue;}
                vector<int> big=span;
                for(int s:span){big.push_back(add(x,s));big.push_back(add(negv[x],s));}
                sel.push_back(x);self(self,big,p);sel.pop_back();
            }
        };
        rec(rec,vector<int>{0},-1);
        return {nh,(int)lines.size(),n};
    }
};
int main(){
    pw[0]=1;for(int i=1;i<=10;i++)pw[i]=3*pw[i-1];
    for(int x=0;x<81;x++)for(int y=0;y<81;y++)
        for(int i=0;i<4;i++)tab[x][y]+=(dig(x,i)+dig(y,i))%3*pw[i];
    for(int x=1;x<6561;x++){negv[x]=add(x,x);while(!dig(x,pv[x]))pv[x]++;}
    C b;int w,id=0;
    while(cin>>b[0]>>b[1]>>b[2]>>b[3]>>b[4]>>b[5]>>w){
        Core c(b);auto t=c.countspaces();
        cout<<id++<<' '<<c.d<<' '<<t[0]<<' '<<t[1]<<' '<<t[2]<<'\n';
    }
}
'''
with tempfile.TemporaryDirectory(dir=".") as t:
    p=Path(t).resolve()
    (p/"s.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","s.cpp","-o","s"],cwd=p,check=True)
    data="".join(" ".join(map(str,b))+"\n" for b in cores)
    out=subprocess.run([str(p/"s")],input=data,text=True,capture_output=True,check=True,timeout=240)
stats=[tuple(map(int,l.split())) for l in out.stdout.splitlines()]
assert len(stats)==353
for d in sorted({s[1] for s in stats}):
    ss=[s for s in stats if s[1]==d]
    print("dimension",d,"cores",len(ss),"surviving core orbits",sum(s[-1]>0 for s in ss),
          "surviving labelled cores",sum(cores[s[0]][-1] for s in ss if s[-1]),
          "distribution (#surviving spaces : #core orbits)",sorted(Counter(s[-1] for s in ss).items()))
print("top (id, dimension, #hit torsion vectors, #safe points, #safe spaces, masks):",
      [(s,cores[s[0]][:6]) for s in sorted(stats,key=lambda x:-x[-1])[:10]])
```
