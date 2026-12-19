```python
from pathlib import Path
import tempfile, subprocess

work = Path(tempfile.mkdtemp(prefix="cubic-census-", dir=".")).resolve()
print("work", work, flush=True)
(work/"gen.hpp").write_text(r'''
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t;
using L=uint64_t;
inline int lo(U x){return __builtin_ctz(x);}
inline int pop(U x){return __builtin_popcount(x);}
inline U bit(int i){return 1u<<i;}
#define BITS(i,s) for(U _b##i=(s); _b##i; _b##i&=_b##i-1) for(int i=lo(_b##i),_o##i=1;_o##i;_o##i=0)
struct G {
    int n=0; U a[22]{};
    void add(int i,int j){a[i]|=bit(j); a[j]|=bit(i);}
    void del(int i,int j){a[i]&=~bit(j); a[j]&=~bit(i);}
    U nbr(U s)const{U t=0; BITS(i,s)t|=a[i];return t;}
};
struct E {int x,y;};
inline vector<E> edges(const G&g){
    vector<E> r;
    for(int i=0;i<g.n;i++)BITS(j,g.a[i]&~(bit(i+1)-1))r.push_back({i,j});
    return r;
}
inline G split2(G g,E e,E f){
    int u=g.n++,v=g.n++;
    g.del(e.x,e.y);g.del(f.x,f.y);
    g.add(u,e.x);g.add(u,e.y);g.add(v,f.x);g.add(v,f.y);g.add(u,v);return g;
}
inline void diamond(G&g,int p,int q,int a,int b){
    g.add(p,a);g.add(p,b);g.add(q,a);g.add(q,b);g.add(a,b);
}
inline vector<L> shortest_cycles(const G&g,const vector<E>&es){
    int id[22][22],h=g.n; vector<L> cs;
    for(int i=0;i<(int)es.size();i++){auto [x,y]=es[i];id[x][y]=id[y][x]=i;}
    for(int root=0;root<g.n;root++){
        int dep[22],par[22],q[22],b=0,t=0;
        fill(dep,dep+g.n,-1);q[t++]=root;dep[root]=0;par[root]=-1;
        while(b<t){
            int x=q[b++];if(2*dep[x]>=h)continue;
            BITS(y,g.a[x]){
                if(dep[y]<0){q[t++]=y;dep[y]=dep[x]+1;par[y]=x;}
                else if(par[x]!=y)h=min(h,dep[x]+dep[y]+1);
            }
        }
        if(h==3)break;
    }
    for(int r=0;r<g.n;r++){
        auto walk=[&](auto&&self,int x,int first,int d,U used,L m)->void{
            if(d==h-1){
                if(x>first && (g.a[x]&bit(r)))cs.push_back(m|(1ull<<id[x][r]));
                return;
            }
            BITS(y,g.a[x]&~used)self(self,y,first,d+1,used|bit(y),m|(1ull<<id[x][y]));
        };
        U small=bit(r+1)-1;
        BITS(y,g.a[r]&~small)walk(walk,y,y,1,small|bit(y),1ull<<id[r][y]);
    }
    if(cs.empty())abort();
    return cs;
}
// op 0: n-2 parent; op 1: n-4 parent; op 2: n-6 parent.
template<class F> void children(const G&p,int op,F&&out){
    auto es=edges(p);int n=p.n;
    if(op==1 || op==2){
        for(auto [x,y]:es){
            G g=p;g.del(x,y);
            if(op==1){
                g.n+=4;diamond(g,n,n+1,n+2,n+3);g.add(x,n);g.add(y,n+1);
            }else{
                g.n+=6;diamond(g,n,n+1,n+2,n+3);g.add(n,n+4);g.add(n+1,n+4);
                g.add(n+4,n+5);g.add(n+5,x);g.add(n+5,y);
            }
            out(g);
        }return;
    }
    // A triangle with distinct exterior neighbours contracts to a simple vertex.
    for(int v=0;v<n;v++){
        int x=lo(p.a[v]),y=lo(p.a[v]&~bit(x));
        out(split2(p,{v,x},{v,y}));
    }
    // A diamond whose exterior neighbours are adjacent: insert a rung
    // immediately outside the two tips of a smaller diamond.
    for(auto [a,b]:es){
        U t=p.a[a]&p.a[b];if(pop(t)!=2)continue;
        int i=lo(t),j=lo(t&~bit(i));if(p.a[i]&bit(j))continue;
        U c=bit(a)|bit(b);
        out(split2(p,{i,lo(p.a[i]&~c)},{j,lo(p.a[j]&~c)}));
    }
    // In a bridgeless triangle-free child of girth h+1, suppressing the
    // edge leaving a shortest cycle produces a connected parent of girth h.
    // Every shortest parent cycle must be hit by a subdivided edge.
    auto cs=shortest_cycles(p,es);int h=__builtin_popcountll(cs[0]);
    L first=cs[0],done=0,all=(1ull<<es.size())-1;
    while(first){
        int i=__builtin_ctzll(first);L bi=1ull<<i;first^=bi;done|=bi;
        L ok=all&~done;
        for(L c:cs)if(!(c&bi))ok&=c;
        if(!ok)continue;
        auto e=es[i];U near=bit(e.x)|bit(e.y);
        for(int k=0;k<h-3;k++)near|=p.nbr(near);
        while(ok){
            int j=__builtin_ctzll(ok);ok&=ok-1;auto f=es[j];
            if(!(near&(bit(f.x)|bit(f.y))))out(split2(p,e,f));
        }
    }
}
inline vector<E> bridge_ports(const G&p){
    auto es=edges(p);auto cs=shortest_cycles(p,es);
    if(__builtin_popcountll(cs[0])!=3)return es;
    L ok=~0ull;for(L c:cs)ok&=c;
    vector<E> r;while(ok){int i=__builtin_ctzll(ok);ok&=ok-1;r.push_back(es[i]);}return r;
}
template<class F> void bridge_join(const G&p,const G&q,const vector<E>&ep,const vector<E>&eq,F&&out){
    if(ep.empty()||eq.empty())return;
    G g=p;g.n+=q.n;
    for(int i=0;i<q.n;i++)g.a[p.n+i]=q.a[i]<<p.n;
    for(auto e:ep)for(auto f:eq)out(split2(g,e,{f.x+p.n,f.y+p.n}));
}
inline U mix(U x){x^=x>>16;x*=0x7feb352du;x^=x>>15;x*=0x846ca68bu;return x^(x>>16);}
inline L wide(L x){x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return x^(x>>31);}
inline L invariant(const G&g,U*c){
    U r[22],s[22],d[22];int adj[22][3];
    for(int i=0;i<g.n;i++){
        U z=g.a[i];int x=lo(z);z&=z-1;int y=lo(z),w=lo(z&(z-1));
        adj[i][0]=x;adj[i][1]=y;adj[i][2]=w;
        U b=g.a[x]|g.a[y]|g.a[w];r[i]=b|g.a[i];
        c[i]=pop(r[i])*8+pop(b&g.a[i]);
    }
    for(int k=0;k<3;k++){
        for(int i=0;i<g.n;i++){
            auto a=adj[i];s[i]=r[a[0]]|r[a[1]]|r[a[2]];
            c[i]=c[i]*23+pop(s[i]);
        }
        memcpy(r,s,g.n*sizeof(U));
    }
    for(int i=0;i<g.n;i++)c[i]=mix(c[i]);
    for(int k=0;k<4;k++){
        for(int i=0;i<g.n;i++){
            auto a=adj[i];d[i]=mix(c[i]*59u+c[a[0]]+c[a[1]]+c[a[2]]);
        }
        memcpy(c,d,g.n*sizeof(U));
    }
    L h=0;for(int i=0;i<g.n;i++)h+=wide(c[i]);return h;
}
// Hash equality only selects a bucket. This routine must exhibit a bijection.
inline bool iso(const G&g,const G&t,const U*c,const U*d){
    U poss[22];int n=g.n;
    for(int i=0;i<n;i++){
        U s=0;for(int j=0;j<n;j++)if(c[i]==d[j])s|=bit(j);
        if(!s)return false;poss[i]=s;
    }
    auto rec=[&](auto&&self,U left,U free,const U*opts)->bool{
        if(!left)return true;
        int best=-1,sz=23;U p=0;
        BITS(i,left){U s=opts[i]&free;int k=pop(s);if(k<sz){best=i;sz=k;p=s;if(k<=1)break;}}
        left^=bit(best);
        BITS(j,p){
            U next[22];bool good=true;
            BITS(i,left){
                U allowed=(g.a[best]&bit(i))?t.a[j]:~t.a[j];
                if(!(next[i]=opts[i]&free&~bit(j)&allowed)){good=false;break;}
            }
            if(good&&self(self,left,free^bit(j),next))return true;
        }return false;
    };
    return rec(rec,bit(n)-1,bit(n)-1,poss);
}
struct Census{
    vector<G> gs;vector<array<U,22>> sig;vector<int> next;
    unordered_map<L,int> head;L attempts=0,collisions=0;
    void put(const G&g){
        ++attempts;array<U,22> c{};L h=invariant(g,c.data());
        auto [it,newkey]=head.emplace(h,-1);
        for(int i=it->second;i>=0;i=next[i])if(iso(g,gs[i],c.data(),sig[i].data()))return;
        if(!newkey)++collisions;
        next.push_back(it->second);it->second=gs.size();gs.push_back(g);sig.push_back(c);
    }
};
inline string file(int n){return "g"+to_string(n)+".bin";}
inline vector<G> load(int n){
    ifstream f(file(n),ios::binary|ios::ate);if(!f)abort();auto size=f.tellg();f.seekg(0);
    vector<G> r(size/sizeof(G));f.read((char*)r.data(),size);if(!f)abort();return r;
}
inline void save(int n,const vector<G>&v){
    ofstream f(file(n),ios::binary);f.write((const char*)v.data(),v.size()*sizeof(G));if(!f)abort();
}
inline const int counts[]={0,0,1,2,5,19,85,509,4060,41301,510489,7319447};
''')
(work/"small.cpp").write_text(r'''
#include "gen.hpp"
int main(int argc,char**argv){
    int start=atoi(argv[1]),end=atoi(argv[2]);
    if(start<=4){G p;p.n=4;for(int i=0;i<4;i++)for(int j=0;j<i;j++)p.add(i,j);save(4,{p});}
    for(int n=max(6,start);n<=end;n+=2){
        auto t=chrono::steady_clock::now();Census c;
        auto put=[&](const G&g){c.put(g);};
        for(int op=0;op<3;op++)if(n-2-2*op>=4)
            for(const G&p:load(n-2-2*op))children(p,op,put);
        for(int a=4,b=n-6;a<=b;a+=2,b-=2){
            auto xs=load(a),ys=load(b);vector<vector<E>> yp;
            for(auto&y:ys)yp.push_back(bridge_ports(y));
            for(int i=0;i<(int)xs.size();i++){auto xp=bridge_ports(xs[i]);
                for(int j=(a==b?i:0);j<(int)ys.size();j++)bridge_join(xs[i],ys[j],xp,yp[j],put);
            }
        }
        cout<<n<<" classes "<<c.gs.size()<<" attempts "<<c.attempts<<" hash ties between classes "<<c.collisions
            <<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
        if((int)c.gs.size()!=counts[n/2])return 2;
        save(n,c.gs);
    }
}
''')
p=subprocess.run(["g++","-O3","-march=native","-std=c++17","small.cpp","-o","small"],
                 cwd=work,capture_output=True,text=True)
print(p.stderr)
p.check_returncode()
p=subprocess.run(["./small","4","18"],cwd=work,capture_output=True,text=True,timeout=240)
print(p.stdout,p.stderr,"return",p.returncode)
```
