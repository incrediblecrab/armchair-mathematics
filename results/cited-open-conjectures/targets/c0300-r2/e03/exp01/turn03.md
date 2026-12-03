```python
from pathlib import Path
import subprocess, shutil

dirs = list(Path(".").glob("ht-port-search-*/poly22.g6"))
if not dirs:
    print("Previous generated census was not retained.")
else:
    work = dirs[0].resolve().parent
    src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
using namespace std;
using U=uint64_t;
using Domains=array<U,24>;
int n,nb[24],mask8[56],idx[256],steps,limitSteps;
U allowed[56],full=(U(1)<<56)-1;
int pc(U x){return __builtin_popcountll(x);}
int bit(U x){return __builtin_ctzll(x);}
void init(){
    int k=0;
    for(int i=0;i<256;i++)if(pc(i)==3){idx[i]=k;mask8[k++]=i;}
    for(int i=0;i<56;i++)for(int j=0;j<56;j++)
        if(!(mask8[i]&mask8[j]))allowed[i]|=U(1)<<j;
}
bool prop(Domains& d,unsigned todo){
    while(todo){
        int v=bit(todo);todo&=todo-1;
        U m=d[v],a=0;
        if(pc(m)>10)continue; // Omitting an arc revision cannot discard a solution.
        while(m){a|=allowed[bit(m)];m&=m-1;}
        for(unsigned s=nb[v];s;s&=s-1){
            int w=bit(s);U f=d[w]&a;
            if(!f)return false;
            if(f!=d[w]){d[w]=f;todo|=1u<<w;}
        }
    }
    return true;
}
bool solve(Domains& d){
    if(++steps>limitSteps)return false;
    int v=-1,best=100000;
    for(int i=0;i<n;i++){
        int k=pc(d[i]);if(k<2)continue;
        int score=k*128;
        for(unsigned s=nb[i];s;s&=s-1)
            if(pc(d[bit(s)])>1)score-=20-min(18,pc(d[bit(s)]));
        if(score<best){best=score;v=i;}
    }
    if(v<0)return true;
    for(U choices=d[v];choices&&steps<=limitSteps;choices&=choices-1){
        Domains e=d;e[v]=choices&-choices;
        if(prop(e,1u<<v)&&solve(e)){d=e;return true;}
    }
    return false;
}
int main(int argc,char**argv){
    init();assert(argc>=3);limitSteps=stoi(argv[1]);
    for(int file=2;file<argc;file++){
        string path=argv[file],g;ifstream in(path);assert(in.good());
        ofstream cert(path+".tickets"),unknown(path+".pending");
        int cores=0,eligible=0,total=0,c1=0,c2=0,pend=0,maxsteps=0;
        while(in>>g){
            ++cores;n=g[0]-63;assert(4<=n&&n<=22);
            fill(nb,nb+n,0);
            for(int j=1,k=0;j<n;j++)for(int i=0;i<j;i++,k++)
                if(((g[1+k/6]-63)>>(5-k%6))&1){
                    nb[i]|=1<<j;nb[j]|=1<<i;
                }
            int nt=0;
            for(int i=0;i<n;i++){
                assert(pc(nb[i])==3);
                for(unsigned s=nb[i]>>(i+1);s;s&=s-1)
                    nt+=pc(nb[i]&nb[i+1+bit(s)]);
            }
            assert(nt%3==0);nt/=3;bool had=false;
            for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
                if((nb[i]&(1<<j))&&pc(nb[i]&nb[j])==nt){
                    had=true;++total;nb[i]^=1<<j;nb[j]^=1<<i;
                    bool ok=false;
                    for(int shared:{1,2}){
                        Domains d;d.fill(full);
                        d[i]=U(1)<<idx[7];d[j]=U(1)<<idx[shared==1?25:11];
                        steps=0;
                        if(prop(d,(1u<<i)|(1u<<j))&&solve(d)){
                            int ticket[8]{};
                            for(int a=0;a<n;a++){
                                assert(pc(d[a])==1);int m=mask8[bit(d[a])];
                                assert(pc(m)==3);
                                for(unsigned s=nb[a];s;s&=s-1)
                                    assert(!(m&mask8[bit(d[bit(s)])]));
                                for(int l=0;l<8;l++)if(m&(1<<l))ticket[l]|=1<<a;
                            }
                            assert(pc(mask8[bit(d[i])]&mask8[bit(d[j])])==shared);
                            cert<<g<<" "<<i<<" "<<j<<" "<<shared;
                            for(int t:ticket)cert<<" "<<hex<<t<<dec;
                            cert<<"\n";
                            (shared==1?c1:c2)++;maxsteps=max(maxsteps,steps);
                            ok=true;break;
                        }
                    }
                    if(!ok){pend++;unknown<<g<<" "<<i<<" "<<j<<"\n";}
                    nb[i]|=1<<j;nb[j]|=1<<i;
                }
            eligible+=had;
        }
        assert(cert&&unknown);
        cout<<path<<" cores="<<cores<<" eligible="<<eligible<<" pairs="<<total
            <<" x=1/8:"<<c1<<" x=2/8:"<<c2<<" pending:"<<pend
            <<" max_success_nodes:"<<maxsteps<<endl;
    }
}
'''
    (work/"screen.cpp").write_text(src)
    subprocess.run([shutil.which("c++") or "g++", "-O3", "-std=c++17",
                    "screen.cpp", "-o", "screen"], cwd=work, check=True, timeout=35)
    subprocess.run(["./screen", "500"]+[f"poly{i}.g6" for i in range(4,23,2)],
                   cwd=work, check=True, timeout=240)
```
