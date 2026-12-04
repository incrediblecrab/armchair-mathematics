```python
from pathlib import Path
import json, shutil, subprocess
import numpy as np

work = next(Path.cwd().glob("triangle_attachment_*/root.npy")).parent
g = json.loads((work/"graph.json").read_text())
b = g["boundary"]
edges = {tuple(sorted(e)) for e in g["edges"]}
geom = [(min(3,sum(v in e for e in edges)) << 8) |
        sum(1 << j for j,u in enumerate(b) if tuple(sorted((u,v))) in edges)
        for v in b]
def repack(r):
    r = int(r)
    return sum(((r >> (6*i)) & 3) << (2*i) |
               ((r >> (6*i+2)) & 15) << (16+4*i) for i in range(len(b)))
rows = [repack(r) for r in np.load(work/"root.npy")]
(work/"seed").write_text(" ".join(map(str,[len(b),*geom,len(rows),*rows]))+"\n")
(work/"dp.hpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using V=vector<U>;
using G=vector<int>;
using S=pair<G,V>;
using P=array<int,8>;
int popc(unsigned x){return __builtin_popcount(x);}
int cap[16];
unsigned short wm[24][65536],mm[24][65536];
unsigned char choices[9][65536][7];
void init(){
    for(int m=0;m<16;m++)cap[m]=popc(m)>=3?15:m;
    array<int,4> p={0,1,2,3}; int k=0;
    do{
        int pm[16]={};
        for(int m=0;m<16;m++)for(int j=0;j<4;j++) if(m>>j&1)pm[m]|=1<<p[j];
        for(int x=0;x<65536;x++){
            int y=0,z=0;
            for(int j=0;j<8;j++)y|=p[(x>>(2*j))&3]<<(2*j);
            for(int j=0;j<4;j++)z|=pm[(x>>(4*j))&15]<<(4*j);
            wm[k][x]=y;mm[k][x]=z;
        }
        k++;
    }while(next_permutation(p.begin(),p.end()));
    for(int n=3;n<=8;n++){
        unsigned mask=(1u<<(2*n))-1;
        for(unsigned x=0;x<=mask;x++){
            int name[4]={-1,-1,-1,-1},cnt=0;unsigned target=0;
            for(int j=0;j<n;j++){
                int c=(x>>(2*j))&3;
                if(name[c]<0)name[c]=cnt++;
                target|=name[c]<<(2*j);
            }
            auto q=choices[n][x];
            for(int t=0;t<24;t++)if((wm[t][x]&mask)==target)q[1+q[0]++]=t;
        }
    }
}
U norm(U r,int n){
    unsigned w=r&65535,lo=(r>>16)&65535,hi=r>>32;
    auto q=choices[n][w]; U best=~U(0);
    for(int i=1;i<=q[0];i++){
        int t=q[i];
        U z=(U(mm[t][hi])<<32)|(U(mm[t][lo])<<16)|
            (wm[t][w]&((1u<<(2*n))-1));
        best=min(best,z);
    }
    return best;
}
int cget(U r,int i){return (r>>(2*i))&3;}
int mget(U r,int i){return (r>>(16+4*i))&15;}
U put(int c,int m,int i){return (U(c)<<(2*i))|(U(m)<<(16+4*i));}
P order(int n,int start,int d){
    P p{};for(int j=0;j<n;j++)p[j]=(start+d*j+n)%n;return p;
}
G reorder(const G&g,P p){
    int n=g.size();G h(n);
    for(int j=0;j<n;j++){
        h[j]=g[p[j]]&768;
        for(int t=0;t<n;t++)h[j]|=((g[p[j]]>>p[t])&1)<<t;
    }
    return h;
}
U reorder(U r,int n,P p){
    U s=0;for(int j=0;j<n;j++)s|=put(cget(r,p[j]),mget(r,p[j]),j);
    return s;
}
void uniq(V&v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
S canon(G g,const V&v){
    int n=g.size();G best;vector<P> perms;
    for(int j=0;j<n;j++)for(int d:{1,-1}){
        P p=order(n,j,d);G h=reorder(g,p);
        if(best.empty()||h<best){best=h;perms.clear();}
        if(h==best)perms.push_back(p);
    }
    V r;bool first=true;
    for(P p:perms){
        V t;t.reserve(v.size());
        for(U x:v)t.push_back(norm(reorder(x,n,p),n));
        uniq(t);if(first||t<r){r.swap(t);first=false;}
    }
    return {best,move(r)};
}
S seed(){
    ifstream f("seed");int n,k;f>>n;assert(f&&n==6);
    G g(n);for(int&x:g)f>>x;f>>k;V v(k);for(U&x:v)f>>x;assert(f);
    return canon(g,v);
}
bool pass(U r,const G&g){
    for(int i=0;i<(int)g.size();i++)if(popc(mget(r,i))<(g[i]>>8))return false;
    return true;
}
bool good(const S&s){
    for(U r:s.second)if(pass(r,s.first))return true;
    return false;
}
// a,b[,c] are the first vertices after rotating to the chosen start.
bool legal(const G&g,bool grow){
    return grow?g.size()<8:(g.size()>=4 && !(g[0]&4));
}
G newgeom(const G&g,bool grow,bool tip){
    int n=g.size(),nn=n+(grow?1:-1);G old(nn),h(nn);
    for(int j=0;j<nn;j++)
        old[j]=grow?(j==1?-1:j-(j>1)):(j+(j>=1));
    for(int j=0;j<nn;j++){
        int a=old[j];
        int deg=a<0?2+tip:min(3,(g[a]>>8)+(a==0||a==(grow?1:2))*(1+tip));
        h[j]=deg<<8;
        for(int k=0;k<nn;k++){
            int b=old[k];bool e=a>=0&&b>=0&&(g[a]>>b&1);
            if(grow && ((a==-1&&(b==0||b==1))||(b==-1&&(a==0||a==1))))e=true;
            if(!grow && ((a==0&&b==2)||(a==2&&b==0)))e=true;
            h[j]|=int(e)<<k;
        }
    }
    return h;
}
S step(const S&s,int pos,bool grow,bool tip){
    int n=s.first.size();P p=order(n,pos,1);G g=reorder(s.first,p);
    assert(legal(g,grow));G h=newgeom(g,grow,tip);V v;
    for(U raw:s.second){
        U r=reorder(raw,n,p), tail=0;
        int a=cget(r,0),b=cget(r,1),ma=mget(r,0),mb=mget(r,1);
        if(grow){
            for(int j=2;j<n;j++)tail|=put(cget(r,j),mget(r,j),j+1);
            for(int c=0;c<4;c++){
                if(tip&&(a==b||b==c||c==a))continue;
                for(int t=0;t<(tip?4:1);t++){
                    int bit=tip?(1<<t):0,add=bit|(1<<c);
                    v.push_back(tail|put(a,cap[ma|add],0)|
                        put(c,cap[bit|(1<<a)|(1<<b)],1)|put(b,cap[mb|add],2));
                }
            }
        }else{
            int c=cget(r,2),mc=mget(r,2);
            if(tip&&(a==b||b==c||c==a))continue;
            for(int j=3;j<n;j++)tail|=put(cget(r,j),mget(r,j),j-1);
            for(int t=0;t<(tip?4:1);t++){
                int bit=tip?(1<<t):0;
                if(popc(mb|bit)<min(3,(g[1]>>8)+int(tip)))continue;
                v.push_back(tail|put(a,cap[ma|bit|(1<<c)],0)|
                                 put(c,cap[mc|bit|(1<<a)],1));
            }
        }
    }
    return canon(h,v);
}
''')
(work/"breadth.cpp").write_text(r'''
#include "dp.hpp"
int main(int argc,char**argv){
    init();S root=seed();set<S> visited;auto first=visited.insert(root).first;
    using It=set<S>::iterator;vector<It> layer={first};
    map<It,string> paths;paths[first]="";
    for(int d=0;d<=atoi(argv[1]);d++){
        size_t rows=0,lo=~size_t(0),hi=0,passlo=~size_t(0);map<int,int> sizes;
        for(auto it:layer){
            auto&[g,v]=*it;rows+=v.size();lo=min(lo,v.size());hi=max(hi,v.size());
            size_t k=0;for(U r:v)k+=pass(r,g);
            if(!k){cout<<"HIT canonical moves "<<paths[it]<<endl;return 0;}
            passlo=min(passlo,k);sizes[g.size()]++;
        }
        cout<<"depth "<<d<<" new states "<<layer.size()<<" joint rows "<<rows
            <<" range "<<lo<<".."<<hi<<" min passing rows "<<passlo<<" boundary counts";
        for(auto [n,k]:sizes)cout<<" "<<n<<":"<<k;cout<<endl;
        if(d==atoi(argv[1]))break;
        vector<It> next;
        size_t moves=0;
        for(auto it:layer){
            const auto&g=it->first;int n=g.size();
            for(int i=0;i<n;i++)for(bool grow:{false,true}){
                if(!legal(reorder(g,order(n,i,1)),grow))continue;
                for(bool tip:{false,true}){
                    ++moves;auto [jt,inserted]=visited.insert(step(*it,i,grow,tip));
                    if(inserted){
                        paths[jt]=paths[it]+" "+to_string(i)+(grow?"+":"-")+(tip?"t":"b");
                        next.push_back(jt);
                    }
                }
            }
        }
        cout<<"  legal outgoing moves "<<moves<<endl;layer.swap(next);
    }
}
''')
cc = shutil.which("g++") or shutil.which("clang++")
assert cc
subprocess.run([cc,"-std=c++17","-O3","breadth.cpp","-o","breadth"],cwd=work,check=True)
subprocess.run(["./breadth","2"],cwd=work,check=True)
```
