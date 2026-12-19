```python
import os, shutil, subprocess, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="fourrim8_", dir=".")).resolve()
print("workspace:", work.name, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U = uint32_t;
using N = int64_t;
struct Gap { unsigned char h,p,q; };
using Rule = vector<Gap>;
N D[9][61], G[9][61][9];
vector<Rule> rules[9][61];
bool built[9][61];
N disk(int,int);
N gaps(int r,int p,int q) {
    if (!p || !q) return !r && !p && !q;
    N &v=G[r][p][q]; if(v>=0)return v;
    v=gaps(r,p-1,q-1);
    for(int h=1;h<=r;h++)for(int a=1;a<=p;a++)for(int b=1;b<=q;b++)
        if(N x=disk(h,a+b)) v+=x*gaps(r-h,p-a,q-b);
    return v;
}
N disk(int r,int d) {
    if(r<1 || d<4 || d>7*r+2 || (r-d)%2 || (d%2 && d<9))return 0;
    N &v=D[r][d]; if(v<0)v=gaps(r-1,d-1,8);
    return v;
}
void makerules(vector<Rule>&out,Rule &w,int r,int p,int q) {
    if(!p||!q){if(!p&&!q&&!r)out.push_back(w);return;}
    if(gaps(r,p-1,q-1)){
        w.push_back({0,1,1});makerules(out,w,r,p-1,q-1);w.pop_back();
    }
    for(int h=1;h<=r;h++)for(int a=1;a<=p;a++)for(int b=1;b<=q;b++)
        if(disk(h,a+b)&&gaps(r-h,p-a,q-b)){
            w.push_back({(unsigned char)h,(unsigned char)a,(unsigned char)b});
            makerules(out,w,r-h,p-a,q-b);w.pop_back();
        }
}
auto &getrules(int r,int d){
    if(!built[r][d]){Rule w;makerules(rules[r][d],w,r-1,d-1,8);built[r][d]=true;}
    return rules[r][d];
}
struct Graph {
    U e[31]={};
    int n=4;
    void add(int x,int y){e[x]|=U(1)<<y;e[y]|=U(1)<<x;}
    U step(U b)const{
        U v=0;
        for(;b;b&=b-1)v|=e[__builtin_ctz(b)];
        return v;
    }
    bool bad(int x,int y,int q)const{
        if(q==1 && ((e[x]>>y)&1))return true;
        int t=7-q;
        if(t<0)return false;
        U a=U(1)<<x,b=U(1)<<y;
        for(int i=0;i<t/2;i++)a=step(a);
        for(int i=0;i<(t+1)/2;i++)b=step(b);
        return (a&b)!=0;
    }
};
struct Hole { int r,d; array<unsigned char,32> v; };
struct Jobs { array<Hole,8> h; int n=0; };
N accepted,expanded,rejected;
int target,firstlo,firsthi;
void finish(const Graph& g){
    if(g.n!= (7*target+6)/2)abort();
    ++accepted;
    // CERTIFICATE_HOOK
}
void search(const Graph &g,const Jobs &todo,bool first=false){
    if(!todo.n){finish(g);return;}
    const Hole &z=todo.h[todo.n-1];
    if(z.r==1){Jobs j=todo;--j.n;search(g,j);return;}
    auto &rs=getrules(z.r,z.d);
    int lo=first?firstlo:0, hi=first?min(firsthi,(int)rs.size()):(int)rs.size();
    for(int k=lo;k<hi;k++){
        Graph f=g;Jobs j=todo;--j.n;
        int pos=1; bool ok=true;
        for(Gap t:rs[k]){
            if(!t.h){++pos;continue;}
            int x=z.v[pos%z.d],y=z.v[(pos+t.p)%z.d];
            if(f.bad(x,y,t.q)){ok=false;break;}
            int base=f.n,last=x;
            for(int i=1;i<t.q;i++){if(f.n>=31)abort();f.add(last,f.n);last=f.n++;}
            f.add(last,y);
            if(t.h>1){
                Hole &a=j.h[j.n++];a.r=t.h;a.d=t.p+t.q;
                for(int i=0;i<=t.p;i++)a.v[i]=z.v[(pos+i)%z.d];
                for(int i=1;i<t.q;i++)a.v[t.p+i]=base+t.q-1-i;
            }
            pos+=t.p;
        }
        if(ok){++expanded;search(f,j);}
        else ++rejected;
    }
}
int main(int argc,char**argv){
    fill(&D[0][0],&D[0][0]+9*61,-1);
    fill(&G[0][0][0],&G[0][0][0]+9*61*9,-1);
    target=atoi(argv[1]);firstlo=atoi(argv[2]);firsthi=atoi(argv[3]);
    auto &rs=getrules(target,4);
    cout<<"r="<<target<<" raw="<<disk(target,4)<<" root_rules="<<rs.size()<<endl;
    if(argc>4){
        for(int k=0;k<(int)rs.size();k++){
            N a=1;for(auto t:rs[k])if(t.h)a*=disk(t.h,t.p+t.q);
            cout<<k<<" raw="<<a<<" gaps:";
            for(auto t:rs[k])cout<<" "<<(int)t.h<<"/"<<(int)t.p<<"/"<<(int)t.q;
            cout<<"\n";
        }return 0;
    }
    Graph g;for(int i=0;i<4;i++)g.add(i,(i+1)%4);
    Jobs j{};j.n=1;j.h[0].r=target;j.h[0].d=4;
    for(int i=0;i<4;i++)j.h[0].v[i]=i;
    auto t=chrono::steady_clock::now();
    search(g,j,true);
    cout<<"rules=["<<firstlo<<","<<min(firsthi,(int)rs.size())<<") odd_girth_9="
        <<accepted<<" valid_prefixes="<<expanded<<" rejected_prefixes="<<rejected
        <<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
'''
compiler = shutil.which("g++") or shutil.which("clang++")
if compiler is None:
    print("C++ compiler unavailable")
else:
    (work / "enum.cpp").write_text(src)
    subprocess.run([compiler, "-std=c++17", "-O3", str(work/"enum.cpp"), "-o", str(work/"enum")],
                   check=True)
    for r in (4,6):
        subprocess.run([str(work/"enum"),str(r),"0","100000"],check=True)
    lines = subprocess.check_output([str(work/"enum"),"8","0","0","list"],text=True).splitlines()
    print(lines[0], flush=True)
    bysize=sorted(lines[1:],key=lambda s:-int(s.split()[1][4:]))
    print("six heaviest first-face rules:", *bysize[:6], sep="\n", flush=True)
    try:
        subprocess.run([str(work/"enum"),"8","0","100000"],timeout=185,check=True)
    except subprocess.TimeoutExpired:
        print("Eight-face pass exceeded 185 s; no full count claimed.")
```
