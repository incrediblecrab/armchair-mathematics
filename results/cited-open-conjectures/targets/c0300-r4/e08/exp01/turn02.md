```python
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import subprocess

work = Path(mkdtemp(prefix="ht26-", dir=".")).resolve()
print("Workspace:", work, flush=True)
src = r'''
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
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U = uint64_t;
using B = uint8_t;
static int pc(U x){return __builtin_popcountll(x);}
static int ix(U x){return __builtin_ctzll(x);}
static U one(int i){return U(1)<<i;}
struct Tri {
    B n=0, d[16]{}, a[16][16]{};
    int pos(int v,int w) const {
        for(int i=0;i<d[v];++i) if(a[v][i]==w) return i;
        abort();
    }
    void insert(int v,int i,int w){
        for(int j=d[v];j>i;--j) a[v][j]=a[v][j-1];
        a[v][i]=w; ++d[v];
    }
    void check() const {
        int darts=0;
        for(int v=0;v<n;++v){
            assert(d[v]>=3); darts+=d[v]; U seen=0;
            for(int i=0;i<d[v];++i){
                int p=a[v][i],q=a[v][(i+1)%d[v]];
                assert(p<n && p!=v && !(seen&one(p))); seen|=one(p);
                assert(a[p][(pos(p,q)+1)%d[p]]==v);
            }
        }
        assert(darts==6*n-12);
    }
};
using Order = array<B,16>;
static string canon(const Tri& g,vector<Order>* orders=nullptr){
    int md=*min_element(g.d,g.d+g.n);
    U bestLocal=~U(0);
    struct Root{int v,i,dir;};
    Root roots[192]; int nr=0;
    for(int v=0;v<g.n;++v) if(g.d[v]==md)
        for(int i=0;i<md;++i) for(int dir:{1,-1}){
            U sig=0; int j=i;
            for(int z=0;z<md;++z){
                sig=(sig<<4)|g.d[g.a[v][j]];
                j+=dir; if(j<0)j=md-1; if(j==md)j=0;
            }
            if(sig<bestLocal){bestLocal=sig; nr=0;}
            if(sig==bestLocal) roots[nr++]={v,i,dir};
        }
    string best;
    for(int r=0;r<nr;++r){
        auto [v,i,dir]=roots[r];
        Order ord{}; int first[16]{}, label[16]; fill(label,label+16,-1);
        ord[0]=v; label[v]=0; first[0]=i; int tail=1;
        char buf[128]; int len=0;
        for(int h=0;h<tail;++h){
            int p=ord[h], j=first[h], d=g.d[p]; buf[len++]=char(d);
            for(int z=0;z<d;++z){
                int q=g.a[p][j];
                if(label[q]<0){
                    label[q]=tail; ord[tail]=q; first[tail++]=g.pos(q,p);
                }
                buf[len++]=char(label[q]);
                j+=dir; if(j<0)j=d-1; if(j==d)j=0;
            }
        }
        assert(tail==g.n);
        int cmp=best.empty()?-1:memcmp(buf,best.data(),len);
        if(cmp<0){best.assign(buf,len); if(orders)orders->clear();}
        if(cmp<=0 && orders)orders->push_back(ord);
    }
    return best;
}
static Tri split(const Tri& old,int v,int i,int k){
    Tri g=old; int x=g.n++, dv=old.d[v], arc=k-2;
    auto at=[&](int j){return int(old.a[v][(i+j)%dv]);};
    int a=at(0),b=at(arc);
    g.insert(a,g.pos(a,v),x);
    g.insert(b,g.pos(b,v)+1,x);
    for(int j=1;j<arc;++j){int w=at(j); g.a[w][g.pos(w,v)]=x;}
    g.d[x]=0;
    for(int j=0;j<=arc;++j)g.a[x][g.d[x]++]=at(j);
    g.a[x][g.d[x]++]=v;
    g.d[v]=0; g.a[v][g.d[v]++]=a; g.a[v][g.d[v]++]=x;
    for(int j=arc;j<dv;++j)g.a[v][g.d[v]++]=at(j);
    assert(g.d[x]==k);
    return g;
}
static string filename(int n){return "tri"+to_string(n)+".bin";}
static void generate(){
    Tri tet; tet.n=4;
    int rows[4][3]={{1,2,3},{0,3,2},{0,1,3},{0,2,1}};
    for(int v=0;v<4;++v){tet.d[v]=3;copy(rows[v],rows[v]+3,tet.a[v]);}
    vector<Tri> layer{tet};
    const int expected[]={0,0,0,0,1,1,2,5,14,50,233,1249,7595,49566,339722};
    for(int n=4;n<=14;++n){
        assert(layer.size()==size_t(expected[n]));
        ofstream f(filename(n),ios::binary);
        for(auto&g:layer){g.check();f.write((const char*)&g,sizeof g);}
        f.close(); assert(f);
        cout<<"triangulations "<<n<<" "<<layer.size()<<endl;
        if(n==14)break;
        vector<Tri> nxt; nxt.reserve(expected[n+1]);
        unordered_set<string> seen; seen.reserve(expected[n+1]*5/4);
        for(const auto&g:layer){
            // A minimum-degree vertex x has degree k<=5. The exterior
            // chords of its link are noncrossing, so some neighbor is an
            // ear of that link. Contract to that neighbor, then invert here.
            for(int k=3;k<=5;++k){
                int low=0;
                for(int w=0;w<n;++w)if(g.d[w]<k) low|=1<<w;
                for(int v=0;v<n;++v){
                    if(g.d[v]+4-k<k)continue;
                    for(int i=0;i<g.d[v];++i){
                        int a=g.a[v][i],b=g.a[v][(i+k-2)%g.d[v]];
                        if(k==3 && (v>a || v>b))continue;
                        if(low & ~((1<<v)|(1<<a)|(1<<b)))continue;
                        if(g.d[a]+1<k || g.d[b]+1<k)continue;
                        Tri h=split(g,v,i,k);
                        if(seen.emplace(canon(h)).second)nxt.push_back(h);
                    }
                }
            }
        }
        layer.swap(nxt);
    }
}
struct Setup{
    int n,m=0,k=0,tri=0;
    U inc[16]{}, allowS[48]{},allowD[48]{};
    int ends[48][2]{}, hit[48]{}, primal[48][2]{};
    vector<array<B,48>> autos;
    Setup(const Tri&g):n(g.n){
        int num[16][16]; memset(num,-1,sizeof num);
        for(int a=0;a<n;++a){
            if(g.d[a]==3)tri|=1<<a;
            for(int b=a+1;b<n;++b)
                if(find(g.a[a],g.a[a]+g.d[a],b)!=g.a[a]+g.d[a]){
                    int e=m++; num[a][b]=num[b][a]=e;
                    ends[e][0]=a;ends[e][1]=b;inc[a]|=one(e);inc[b]|=one(e);
                }
        }
        vector<array<int,3>> faces;
        for(int a=0;a<n;++a)for(int j=0;j<g.d[a];++j){
            int b=g.a[a][j],c=g.a[a][(j+1)%g.d[a]];
            if(a<b && a<c)faces.push_back({a,min(b,c),max(b,c)});
        }
        sort(faces.begin(),faces.end());k=faces.size();assert(k==2*n-4);
        for(int e=0;e<m;++e){
            int a=ends[e][0],b=ends[e][1],ct=0;
            for(int z=0;z<k;++z)if(binary_search(faces[z].begin(),faces[z].end(),a)
                                     && binary_search(faces[z].begin(),faces[z].end(),b)){
                assert(ct<2);primal[e][ct++]=z;
            }
            assert(ct==2);
            U used=inc[a]|inc[b];
            allowD[e]=(one(m)-1)&~used;
            allowS[e]=allowD[e];
            for(int v:{a,b}){
                int i=g.pos(v,a+b-v),dv=g.d[v];
                for(int j:{(i+1)%dv,(i+dv-1)%dv})
                    allowS[e]|=one(num[v][g.a[v][j]]);
            }
            hit[e]=tri&((1<<a)|(1<<b));
        }
        vector<Order> orders;canon(g,&orders);
        for(size_t j=1;j<orders.size();++j){
            int pi[16];
            for(int i=0;i<n;++i)pi[orders[0][i]]=orders[j][i];
            array<B,48> P{};
            for(int e=0;e<m;++e){
                int f=num[pi[ends[e][0]]][pi[ends[e][1]]];assert(f>=0);P[e]=f;
            }
            autos.push_back(P);
        }
    }
    static U image(U s,const array<B,48>&p){
        U z=0;for(;s;s&=s-1)z|=one(p[ix(s)]);return z;
    }
    bool representative(U s,U t)const{
        for(auto&P:autos){
            U tt=image(t,P);
            if(tt<t || (tt==t && image(s,P)<s))return false;
        }
        return true;
    }
    template<class Fn> void rec(U s,U t,int missing,int need,U S,U T,Fn& fn) const{
        if(!need){if(!missing && representative(S,T))fn(S,T);return;}
        if(pc(unsigned(missing))>2*need || pc(s)+pc(t)<need)return;
        U options=s;
        if(missing){
            // Every completion hits this triangular kernel face. Branch on
            // its first selected edge, excluding earlier ones from siblings.
            options&=inc[ix(unsigned(missing))];
        }
        while(options){
            U b=options&-options;options-=b;
            int e=ix(b);bool twice=t&b;
            s&=~b;t&=~b;
            rec(s&allowS[e],t&allowD[e],missing&~hit[e],need-1,S|b,T,fn);
            if(twice && need>=2)
                rec(s&allowD[e],t&allowD[e],missing&~hit[e],need-2,S,T|b,fn);
        }
    }
    template<class Fn>void enumerate(int d,Fn fn)const{
        if(2*d>2*n+pc(unsigned(tri)))return;
        rec(one(m)-1,one(m)-1,tri,d,0,0,fn);
    }
    vector<pair<int,int>> edges(U S,U T)const{
        vector<pair<int,int>> out;int next=k;
        for(int e=0;e<m;++e){
            int a=primal[e][0],b=primal[e][1];
            int len=bool(S&one(e))+2*bool(T&one(e));
            for(int j=0;j<len;++j){out.emplace_back(a,next);a=next++;}
            out.emplace_back(a,b);
        }
        assert(next==26);return out;
    }
};
#ifndef HT26_LIBRARY
int main(int argc,char**argv){
    if(argc==1){generate();return 0;}
    int d=atoi(argv[1]), n=15-d/2;
    ifstream f(filename(n),ios::binary);assert(f);
    Tri g; U count[8]{},kernels=0,live=0;
    while(f.read((char*)&g,sizeof g)){
        ++kernels;
        int n3=count_if(g.d,g.d+n,[](int z){return z==3;});
        if(n3>2*d || 2*d>2*n+n3)continue;
        Setup K(g);bool yes=false;
        K.enumerate(d,[&](U s,U t){++count[pc(t)];yes=true;});
        live+=yes;
    }
    U total=0;for(U z:count)total+=z;
    cout<<"CENSUS d="<<d<<" kernels="<<kernels<<" live="<<live<<" graphs="<<total
        <<" by_number_of_double_edges=";
    for(int i=0;i<=d/2;++i)cout<<(i?",":"")<<count[i];cout<<endl;
    if(d==12)assert(total==0);
    if(d==10)assert(total==15367);
}
#endif
'''
(work / "kernel.cpp").write_text(src)
t0 = monotonic()
subprocess.run(["g++", "-std=c++17", "-O3", "kernel.cpp", "-o", "kernel"], cwd=work, check=True)
subprocess.run(["./kernel"], cwd=work, check=True, timeout=220)
for d in (12, 10, 8, 6, 4, 2):
    budget = 280 - (monotonic() - t0)
    if budget < 2:
        break
    try:
        subprocess.run(["./kernel", str(d)], cwd=work, check=True, timeout=budget)
    except subprocess.TimeoutExpired:
        print("Counting interrupted at d =", d, "; complete kernel layers saved.", flush=True)
        break
print("Elapsed seconds:", round(monotonic() - t0, 1), flush=True)
```
