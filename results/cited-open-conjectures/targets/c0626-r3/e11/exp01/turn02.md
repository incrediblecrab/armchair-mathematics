```python
from pathlib import Path
import shutil, subprocess
work = Path("/home/runner/work/_temp/w/egz45_jr5vry5y")
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using C6=array<int,6>;
int p3[11],negv[6561],d,N,h,add4[81][81];
int add(int x,int y){return add4[x%81][y%81]+81*add4[x/81][y/81];}
int piv(int x){int i=0;while(x%3==0){x/=3;i++;}return i;}
int dig(int x,int i){return x/p3[i]%3;}
struct Core{
    vector<int> e,ax; C6 b;
    Core(C6 B):b(B){
        for(int i=0;i<4;i++)for(int j=0;j<6;j++)if(b[j]>>i&1)e.push_back(6*i+j);
        int basis[10][10]={};
        for(int v=0;v<10;v++){
            auto val=[&](int a){return int(a/6==v || 4+a%6==v);};
            int r[10];for(int i=0;i<10;i++)r[i]=(3+val(e[i])-val(e[0]))%3;
            for(int i=0;i<10;i++)if(r[i]){
                if(basis[i][i]){
                    int k=3-r[i];
                    for(int j=i;j<10;j++)r[j]=(r[j]+k*basis[i][j])%3;
                }else{
                    int k=r[i];for(int j=i;j<10;j++)basis[i][j]=k*r[j]%3;
                    ax.push_back(v);break;
                }
            }
        }
        d=ax.size();N=p3[d];h=max(0,d-5);
    }
    int pack(const int *s,int div)const{
        int u=0;
        for(int i=0;i<d;i++)u+=s[ax[i]]/div%3*p3[i];
        return u;
    }
    template<class F> void digits(F f)const{
        int s[10]={};
        auto rec=[&](auto&& self,int i,int len)->void{
            if(i==10){f(s,len);return;}
            int a=e[i]/6,b=4+e[i]%6;
            for(int t=0;t<=2;t++){
                self(self,i+1,len+t);s[a]++;s[b]++;
            }
            s[a]-=3;s[b]-=3;
        };
        rec(rec,0,0);
    }
    vector<char> highzero()const{
        vector<vector<int>> z(16);vector<vector<char>> seen(16,vector<char>(N));
        vector<pair<int,int>> starts;
        digits([&](int*s,int len){
            if(len<=15){
                int v=pack(s,1);
                if(!seen[len][v]){seen[len][v]=1;z[len].push_back(v);}
            }
            if(len%3==0 && !pack(s,1)) starts.emplace_back(15-len/3,pack(s,3));
        });
        vector<char> hit(N);
        for(auto [j,k]:starts)for(int v:z[j])hit[add(k,v)]=1;
        return hit;
    }
};
int main(){
    p3[0]=1;for(int i=1;i<=10;i++)p3[i]=3*p3[i-1];
    for(int x=0;x<81;x++)for(int y=0;y<81;y++){
        for(int i=0;i<4;i++)add4[x][y]+=(dig(x,i)+dig(y,i))%3*p3[i];
    }
    for(int x=0;x<6561;x++)negv[x]=add(x,x);
    ifstream in("cores");ofstream out("core_spaces"),meta("core_stats");
    C6 b;int w,id=0;map<int,array<long long,4>> hist;
    while(in>>b[0]>>b[1]>>b[2]>>b[3]>>b[4]>>b[5]>>w){
        Core c(b);auto hit=c.highzero();
        vector<char> ok(N);vector<int> lines,selected;
        int nspace=0,npoint=0;
        for(int x=1;x<N;x++)if(!hit[x]&&!hit[negv[x]]){
            ok[x]=1;if(dig(x,piv(x))==1)lines.push_back(x);
        }
        npoint=lines.size();
        auto rec=[&](auto&& self,const vector<int>&span,int last)->void{
            if((int)selected.size()==h){
                nspace++;out<<id;for(int x:selected)out<<' '<<x;out<<'\n';return;
            }
            for(int x:lines){
                int p=piv(x);
                if(p<=last || d-1-p<h-1-(int)selected.size())continue;
                bool good=true;
                for(int s:selected)if(dig(s,p))good=false;
                if(!good)continue;
                for(int s:span)if(!ok[add(x,s)]){good=false;break;}
                if(!good)continue;
                vector<int> bigger=span;
                for(int s:span){bigger.push_back(add(x,s));bigger.push_back(add(negv[x],s));}
                selected.push_back(x);self(self,bigger,p);selected.pop_back();
            }
        };
        if(!hit[0])rec(rec,vector<int>{0},-1);
        meta<<id<<' '<<d<<' '<<count(hit.begin(),hit.end(),1)<<' '<<npoint<<' '<<nspace<<'\n';
        hist[d][0]++;hist[d][1]+=!hit[0];hist[d][2]+=nspace>0;hist[d][3]+=nspace;
        id++;
    }
    for(auto [dim,v]:hist){
        cout<<"effective dimension "<<dim<<" cores / miss zero / survive / surviving spaces:";
        for(auto n:v)cout<<' '<<n;cout<<'\n';
    }
}
'''
(work/"spaces.cpp").write_text(src)
cc=shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-std=c++17","-O3","spaces.cpp","-o","spaces"],cwd=work,check=True)
subprocess.run([str(work/"spaces")],cwd=work,check=True,timeout=245)
stats=[tuple(map(int,l.split())) for l in (work/"core_stats").read_text().splitlines()]
ext=dict(tuple(map(int,l.split())) for l in (work/"profile").read_text().splitlines())
cores=[tuple(map(int,l.split())) for l in (work/"cores").read_text().splitlines()]
print("residual 85-term tables (core-representative records / labelled):",
      sum(ext.get(i,0) for i,d,m,p,n in stats if n),
      sum(ext.get(i,0)*cores[i][-1] for i,d,m,p,n in stats if n))
print("largest (id,d,#3-divisible margins,#available lines,#surviving spaces):",
      sorted(stats,key=lambda r:-r[-1])[:15])
```
