```python
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <memory>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t;
using L=uint64_t;
using P=array<int,6>;
P id={0,1,2,3,4,5};
int pc(U x){return __builtin_popcount(x);}
int sat(int m){return pc(m)>=3?15:m;}
struct Word {int w=0;vector<int> perms;};
Word normword[7][4096];
int perm12[24][4096];
vector<P> orders[7];
void init(){
    array<int,4> p={0,1,2,3};
    int h=0;
    do{
        int q[16]={};
        for(int m=0;m<16;m++)for(int j=0;j<4;j++)if(m&(1<<j))q[m]|=1<<p[j];
        for(int m=0;m<4096;m++)perm12[h][m]=q[m&15]|(q[(m>>4)&15]<<4)|(q[m>>8]<<8);
        h++;
    }while(next_permutation(p.begin(),p.end()));
    for(int n=3;n<=6;n++){
        for(int r=0;r<n;r++)for(int d:{1,-1}){
            P q=id;for(int j=0;j<n;j++)q[j]=(r+j*d+n)%n;
            orders[n].push_back(q);
        }
        for(int w=0;w<(1<<(2*n));w++){
            int lab[4]={-1,-1,-1,-1},next=0;
            auto& z=normword[n][w];
            for(int j=0;j<n;j++){
                int c=(w>>(2*j))&3;
                if(lab[c]<0)lab[c]=next++;
                z.w|=lab[c]<<(2*j);
            }
            for(int k=0;k<24;k++){
                bool ok=true;
                for(int c=0;c<4;c++)if(lab[c]>=0 && perm12[k][1<<c]!=(1<<lab[c]))ok=false;
                if(ok)z.perms.push_back(k);
            }
        }
    }
}
struct Group {int w;vector<U> masks;};
using Table=vector<Group>;
void emit(vector<L>&v,int n,int w,U m){
    const auto&z=normword[n][w];U prev=~U(0);
    for(int k:z.perms){
        U x=perm12[k][m&4095]|(U(perm12[k][m>>12])<<12);
        if(x!=prev)v.push_back((L(z.w)<<24)|x);
        prev=x;
    }
}
Table reduce_rows(vector<L>&v){
    sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
    Table t;
    for(size_t i=0;i<v.size();){
        int w=v[i]>>24;vector<U>a,keep;
        while(i<v.size() && int(v[i]>>24)==w)a.push_back(v[i++]&0xffffff);
        sort(a.begin(),a.end(),[](U x,U y){int d=pc(x)-pc(y);return d?d>0:x<y;});
        for(U x:a){
            bool hit=false;
            for(U y:keep)if((x&y)==x){hit=true;break;}
            if(!hit)keep.push_back(x);
        }
        t.push_back({w,move(keep)});
    }
    return t;
}
bool covers(const Table&a,const Table&b){
    if(a.size()<b.size())return false;
    size_t i=0;
    for(auto&g:b){
        while(i<a.size()&&a[i].w<g.w)i++;
        if(i==a.size()||a[i].w!=g.w)return false;
        for(U x:g.masks){
            bool hit=false;
            for(U y:a[i].masks)if((x&y)==x){hit=true;break;}
            if(!hit)return false;
        }
        i++;
    }
    return true;
}
Table reorder(const Table&t,int n,P p){
    if(p==id)return t;
    vector<L>v;
    for(auto&g:t){
        int w=0;
        for(int j=0;j<n;j++)w|=((g.w>>(2*p[j]))&3)<<(2*j);
        for(U m:g.masks){
            U x=0;for(int j=0;j<n;j++)x|=((m>>(4*p[j]))&15)<<(4*j);
            emit(v,n,w,x);
        }
    }
    return reduce_rows(v);
}
struct Geo{int n=0,hi=0;array<int,6> adj{};};
void edge(Geo&g,int a,int b){g.adj[a]|=1<<b;g.adj[b]|=1<<a;}
L key(const Geo&g){
    L k=(g.n<<6)|g.hi;for(int a:g.adj)k=(k<<6)|a;return k;
}
Geo reorder(const Geo&g,P p){
    Geo h;h.n=g.n;
    for(int j=0;j<g.n;j++){
        h.hi|=((g.hi>>p[j])&1)<<j;
        for(int i=0;i<g.n;i++)h.adj[j]|=((g.adj[p[j]]>>p[i])&1)<<i;
    }
    return h;
}
struct Layout{L k;Geo g;P p;vector<P> aut;};
map<L,Layout> layouts;
const Layout&layout(const Geo&g){
    L raw=key(g);
    auto it=layouts.find(raw);if(it!=layouts.end())return it->second;
    Layout l;l.k=~L(0);
    for(P p:orders[g.n]){
        Geo h=reorder(g,p);L k=key(h);
        if(k<l.k){l.k=k;l.g=h;l.p=p;}
    }
    for(P p:orders[g.n])if(key(reorder(l.g,p))==l.k)l.aut.push_back(p);
    return layouts.emplace(raw,move(l)).first->second;
}
struct State{Geo g;Table t;vector<Table> orbit;string path;int depth;bool live=true;};
struct Search{
    using Ptr=shared_ptr<State>;
    map<L,vector<Ptr>> basis;
    vector<Ptr> queue;
    int W;
    bool audit=false;
    long long admitted=0,skipped=0,retired=0,moves=0,finishes=0;
    Search(int w):W(w){}
    void insert(Geo g,Table t,string path,int depth){
        moves++;
        const auto&l=layout(g);auto&b=basis[l.k];
        t=reorder(t,g.n,l.p);
        for(auto&s:b)for(auto&u:s->orbit)if(covers(t,u)){skipped++;return;}
        if(audit)throw runtime_error("uncovered transition during fixed-basis audit: "+path);
        for(auto&s:b)for(auto&u:s->orbit)if(covers(u,t)){s->live=false;retired++;break;}
        b.erase(remove_if(b.begin(),b.end(),[](auto&s){
            if(s->live)return false;
            s->orbit.clear();s->t.clear();return true;
        }),b.end());
        auto s=make_shared<State>();s->g=l.g;s->t=move(t);s->depth=depth;
        path+="[";for(int j=0;j<g.n;j++)path+=char('0'+l.p[j]);s->path=path+"]";
        for(P q:l.aut){
            auto u=reorder(s->t,g.n,q);bool dup=false;
            for(auto&v:s->orbit)if(covers(v,u)&&covers(u,v)){dup=true;break;}
            if(!dup)s->orbit.push_back(move(u));
        }
        b.push_back(s);queue.push_back(s);admitted++;
    }
    void seed(int n){
        Geo g;g.n=n;for(int j=0;j<n;j++)edge(g,j,(j+1)%n);
        vector<L>v;
        for(int w=0;w<(1<<(2*n));w++)if(normword[n][w].w==w){
            U m=0;for(int j=0;j<n;j++){
                int a=(w>>(2*((j+n-1)%n)))&3,b=(w>>(2*((j+1)%n)))&3;
                m|=U((1<<a)|(1<<b))<<(4*j);
            }
            emit(v,n,w,m);
        }
        insert(g,reduce_rows(v),"R"+to_string(n),0);
    }
    bool finish(const State&s,bool center){
        finishes++;
        for(auto&g:s.t){
            int a=g.w&3,b=(g.w>>2)&3,c=(g.w>>4)&3;
            if(center){if(a!=b&&b!=c&&a!=c)return true;continue;}
            for(U m:g.masks){
                bool ok=true;
                for(int j=0;j<3;j++)if(pc((m>>(4*j))&15)<2+((s.g.hi>>j)&1))ok=false;
                if(ok)return true;
            }
        }
        return false;
    }
    void step(const State&s,bool add,int i,bool center){
        const Geo&g=s.g;int n=g.n,N=add?n+1:n-1;
        int a=add?i:(i+n-1)%n,b=(i+1)%n;
        if(!add && (g.adj[a]&(1<<b)))return;
        int src[6],dst[7],k=0;
        for(int j=0;j<n;j++){
            if(add||j!=i)src[k++]=j;
            if(add&&j==i)src[k++]=n;
        }
        for(int j=0;j<N;j++)dst[src[j]]=j;
        Geo h;h.n=N;
        for(int j=0;j<N;j++){
            int x=src[j];
            if(x<n && (g.hi&(1<<x)))h.hi|=1<<j;
            for(int l=0;l<j;l++)if(x<n && src[l]<n && (g.adj[x]&(1<<src[l])))edge(h,j,l);
        }
        h.hi|=(1<<dst[a])|(1<<dst[b]);
        if(add){
            edge(h,dst[a],dst[n]);edge(h,dst[b],dst[n]);
            if(center)h.hi|=1<<dst[n];
        }else edge(h,dst[a],dst[b]);
        vector<L>v;
        for(auto&gg:s.t){
            int col[7];for(int j=0;j<n;j++)col[j]=(gg.w>>(2*j))&3;
            int A=1<<col[a],B=1<<col[b];
            for(int f=0;f<(add?4:1);f++){
                col[n]=f;int C=1<<col[add?n:i];
                if(center && pc(A|B|C)!=3)continue;
                int w=0;for(int j=0;j<N;j++)w|=col[src[j]]<<(2*j);
                for(U m:gg.masks){
                    if(!add&&!center&&pc((m>>(4*i))&15)<2+((g.hi>>i)&1))continue;
                    U z=0;
                    for(int j=0;j<N;j++){
                        int x=src[j],M=x==n?(A|B):int((m>>(4*x))&15);
                        if(center&&(x==a||x==b||x==n))M=15;
                        else if(x==a)M=sat(M|(add?C:B));
                        else if(x==b)M=sat(M|(add?C:A));
                        z|=U(M)<<(4*j);
                    }
                    emit(v,N,w,z);
                }
            }
        }
        insert(h,reduce_rows(v),s.path+" "+(add?"A":"D")+to_string(i)+(center?"c":"b"),s.depth+1);
    }
    void expand(const State&s){
        int n=s.g.n;
        if(n==3)for(bool c:{false,true})if(!finish(s,c)){
            cout<<"REJECT W="<<W<<" "<<s.path<<" F"<<(c?"c":"b")<<endl;exit(0);
        }
        if(n<W)for(int i=0;i<n;i++)for(bool c:{false,true})step(s,true,i,c);
        if(n>3)for(int i=0;i<n;i++)for(bool c:{false,true})step(s,false,i,c);
    }
    void run(chrono::steady_clock::time_point deadline){
        seed(4);seed(5);int depth=-1;
        for(size_t i=0;i<queue.size();i++){
            auto s=queue[i];if(!s->live)continue;
            if(depth!=s->depth){
                depth=s->depth;cout<<"W="<<W<<" depth="<<depth<<" live="<<admitted-retired
                                   <<" transitions+seeds="<<moves<<endl;
            }
            if(chrono::steady_clock::now()>deadline){
                cout<<"PARTIAL W="<<W<<" queue head="<<i<<" of "<<queue.size()<<endl;return;
            }
            expand(*s);
        }
        int by[7]={};size_t rows=0,maxrows=0;
        for(auto&kv:basis)for(auto&s:kv.second){
            by[s->g.n]++;size_t r=0;for(auto&g:s->t)r+=g.masks.size();
            rows+=r;maxrows=max(maxrows,r);
        }
        cout<<"CLOSED W="<<W<<" by frontier size 3..6:";
        for(int n=3;n<=6;n++)cout<<" "<<by[n];
        cout<<"; geometries="<<basis.size()<<" transitions+seeds="<<moves<<" admitted="<<admitted
            <<" skipped="<<skipped<<" retired="<<retired<<" finishes="<<finishes
            <<" rows="<<rows<<" maxrows="<<maxrows<<endl;
        audit=true;moves=skipped=finishes=0;seed(4);seed(5);
        for(auto&kv:basis)for(auto&s:kv.second){
            if(chrono::steady_clock::now()>deadline){cout<<"fixed-basis audit timed out"<<endl;return;}
            expand(*s);
        }
        cout<<"FIXED-BASIS AUDIT W="<<W<<" covered transitions+seeds="<<skipped
            <<" of "<<moves<<" accepting finishes="<<finishes<<endl;
    }
};
int main(){
    init();
    auto until=chrono::steady_clock::now()+chrono::seconds(255);
    for(int w:{5,6})Search(w).run(until);
}
'''
with tempfile.TemporaryDirectory(prefix="shell_closure_") as tmp:
    p = Path(tmp)
    (p / "search.cpp").write_text(src)
    subprocess.run(["g++", "-O3", "-march=native", "-std=c++17",
                    str(p / "search.cpp"), "-o", str(p / "search")], check=True)
    subprocess.run([str(p / "search")], check=True, timeout=278)
```
