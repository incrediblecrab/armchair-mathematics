```python
from pathlib import Path
import subprocess, time

wd = Path("arm19_exact")
wd.mkdir(exist_ok=True)
(wd/"graph.hpp").write_text(r'''
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U = uint32_t;
using E = pair<int,int>;
inline int low(U x){return __builtin_ctz(x);}
inline int pop(U x){return __builtin_popcount(x);}
struct G{
    int n=0; U a[26]={};
    void add(int u,int v){assert(u!=v && !(a[u]>>v&1)); a[u]|=1u<<v; a[v]|=1u<<u;}
    void del(int u,int v){assert(a[u]>>v&1); a[u]^=1u<<v; a[v]^=1u<<u;}
    vector<E> edges()const{
        vector<E> e;
        for(int i=0;i<n;i++)for(U s=a[i]&(~1u<<i);s;s&=s-1)e.emplace_back(i,low(s));
        return e;
    }
    int port()const{
        int p=-1; for(int i=0;i<n;i++)if(pop(a[i])==2){assert(p<0); p=i;}
        assert(p>=0); return p;
    }
};
inline int subdiv(G &g,E e){
    int p=g.n++;g.del(e.first,e.second);g.add(e.first,p);g.add(e.second,p);return p;
}
inline G triangle(G g){
    int p=g.port(),x=low(g.a[p]),y=low(g.a[p]&(g.a[p]-1));
    int a=g.n++,b=g.n++;g.del(p,x);g.del(p,y);g.add(p,a);g.add(p,b);
    g.add(a,b);g.add(a,x);g.add(b,y);return g;
}
// Append a diamond by a bridge. Its far tip becomes the new port.
inline G diamondArm(G g){
    int q=g.port(),t=g.n++,a=g.n++,b=g.n++,p=g.n++;
    g.add(q,t);g.add(t,a);g.add(t,b);g.add(a,b);g.add(p,a);g.add(p,b);return g;
}
inline G decode(const string &s){
    G g;assert(s.size()%3==0);g.n=s.size()/3;
    for(int i=0;i<g.n;i++)for(int j=0;j<3;j++)
        if(s[3*i+j]!='_')g.a[i]|=1u<<(s[3*i+j]-'A');
    return g;
}
inline string encode(const G &g,const int *lab){
    string s(3*g.n,'_');for(int v=0;v<g.n;v++){
        U z=0;for(U f=g.a[v];f;f&=f-1)z|=1u<<lab[low(f)];
        int k=3*lab[v];for(;z;z&=z-1)s[k++]='A'+low(z);
    }return s;
}
struct Canon{
    const G &g;string best;
    void rec(array<int,26> col,int nc){
        int n=g.n;
        while(nc<n){
            unsigned keys[26];
            for(int i=0;i<n;i++){
                int a=0,b=0,c=0;U f=g.a[i];a=col[low(f)];f&=f-1;
                b=col[low(f)];f&=f-1;if(f)c=col[low(f)];
                if(a>b)swap(a,b);if(b>c)swap(b,c);if(a>b)swap(a,b);
                keys[i]=((((col[i]*32u+a)*32+b)*32+c)*32+i);
            }
            sort(keys,keys+n);
            unsigned last=~0u;int m=0;
            for(int i=0;i<n;i++){unsigned k=keys[i]>>5;if(k!=last){last=k;m++;}
                col[keys[i]&31]=m;}
            if(m==nc)break;nc=m;
        }
        if(nc==n){
            for(int i=0;i<n;i++)col[i]--;
            string s=encode(g,col.data());if(best.empty() || s<best)best=move(s);return;
        }
        U cells[27]={};for(int i=0;i<n;i++)cells[col[i]]|=1u<<i;
        int m=n+1;U chosen=0;
        for(int i=1;i<=nc;i++){int k=pop(cells[i]);if(k>1 && k<m){m=k;chosen=cells[i];}}
        assert(chosen);
        for(U f=chosen;f;f&=f-1){auto c=col;c[low(f)]=nc+1;rec(c,nc+1);}
    }
    string run(){
        pair<uint64_t,int> keys[26];
        for(int v=0;v<g.n;v++){
            U seen=1u<<v,front=seen;uint64_t h=1;
            while(front){
                U reach=0;int internal=0;
                for(U f=front;f;f&=f-1){U a=g.a[low(f)];reach|=a;internal+=pop(a&front);}
                h=h*257+pop(front)*8+internal;front=reach&~seen;seen|=front;
            }
            keys[v]={h,v};
        }
        sort(keys,keys+g.n);array<int,26> col{};int m=0;
        for(int i=0;i<g.n;i++){if(!i || keys[i].first!=keys[i-1].first)m++;col[keys[i].second]=m;}
        rec(col,m);return best;
    }
};
inline string canon(const G &g){return Canon{g,{}}.run();}
''')
(wd/"generate.cpp").write_text(r'''
#include "graph.hpp"
#include <chrono>
int main(){
    vector<G> C[19],A[20];
    int known[]={1,2,5,19,85,509,4060,41301};
    for(int n=4;n<=18;n+=2){
        set<string> out; auto emit=[&](const G &g){out.insert(canon(g));};
        if(n==4){G g;g.n=4;for(int i=0;i<4;i++)for(int j=0;j<i;j++)g.add(i,j);emit(g);}
        for(const G &h:C[n-2]){
            auto es=h.edges();
            for(size_t i=0;i<es.size();i++)for(size_t j=0;j<i;j++){
                G g=h;int p=subdiv(g,es[i]),q=subdiv(g,es[j]);g.add(p,q);emit(g);
            }
        }
        // Replace an edge by a diamond with its two tips as terminals.
        for(const G &h:C[n-4])for(E e:h.edges()){
            G g=h;g.del(e.first,e.second);int x=g.n++,y=g.n++,a=g.n++,b=g.n++;
            g.add(e.first,x);g.add(e.second,y);g.add(x,a);g.add(x,b);
            g.add(y,a);g.add(y,b);g.add(a,b);emit(g);
        }
        // The two diamond tips may instead have a common external neighbor.
        if(n>=10)for(const G &h:A[n-5]){
            G g=h;int q=g.port(),p=g.n++,x=g.n++,y=g.n++,a=g.n++,b=g.n++;
            g.add(q,p);g.add(p,x);g.add(p,y);g.add(x,a);g.add(x,b);
            g.add(y,a);g.add(y,b);g.add(a,b);emit(g);
        }
        cout<<"connected cubic "<<n<<": "<<out.size()<<endl;
        assert((int)out.size()==known[(n-4)/2]);
        ofstream fc("c"+to_string(n)+".txt");
        for(const auto &s:out){fc<<s<<'\n';C[n].push_back(decode(s));}
        if(n+1<=13){
            out.clear();
            for(const G &h:C[n])for(E e:h.edges()){G g=h;subdiv(g,e);emit(g);}
            for(const G &g:A[n-1])emit(triangle(g));
            for(const G &g:A[n-3])emit(diamondArm(g));
            ofstream fa("a"+to_string(n+1)+".txt");
            for(const auto &s:out){fa<<s<<'\n';A[n+1].push_back(decode(s));}
            cout<<"rooted arm "<<n+1<<": "<<out.size()<<endl;
        }
    }
}
''')
subprocess.run(["g++","-std=c++17","-O3","generate.cpp","-o","generate"],cwd=wd,check=True)
t=time.monotonic()
p=subprocess.run(["./generate"],cwd=wd,capture_output=True,text=True,timeout=265)
print(p.stdout,p.stderr,"exit",p.returncode,"seconds",round(time.monotonic()-t,2))
```
