```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time

source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <map>
#include <memory>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <sys/resource.h>
#include <vector>
using namespace std;
using B=uint64_t;
using Bits=vector<B>;
using P=array<int,10>;
using Clock=chrono::steady_clock;
int wt(B x){return __builtin_popcountll(x);}
int sizebits(const Bits&a){int n=0;for(B x:a)n+=wt(x);return n;}
bool has(const Bits&a,int i){return (a[i>>6]>>(i&63))&1;}
void put(Bits&a,int i){a[i>>6]|=B(1)<<(i&63);}
template<class Fn>void each(const Bits&a,Fn fn){
    for(int i=0;i<(int)a.size();i++)for(B z=a[i];z;z&=z-1)fn(i*64+__builtin_ctzll(z));
}
vector<int> owners(string s){vector<int> o;for(int i=0;i<(int)s.size();i++)
    for(int j=0;j<s[i]-'0';j++)o.push_back(i);return o;}
struct Layout{string t;vector<int> ord;};
Layout layout(string s,const vector<int>&I){
    auto o=owners(s);vector<vector<int>> gs(s.size()+1);
    for(int j=0;j<(int)o.size();j++)if(find(I.begin(),I.end(),j)==I.end())gs[o[j]].push_back(j);
    for(int j=0;j<3-(int)I.size();j++)gs.back().push_back(-1-j);
    stable_sort(gs.begin(),gs.end(),[](auto&a,auto&b){return a.size()<b.size();});
    Layout r;for(auto&g:gs)if(g.size()){
        r.t+=char('0'+g.size());r.ord.insert(r.ord.end(),g.begin(),g.end());}
    return r;
}
struct Rel{
    vector<int> off{0},v;
    Bits image(const Bits&a,int n){
        Bits b((n+63)/64);each(a,[&](int i){
            for(int j=off[i];j<off[i+1];j++)put(b,v[j]);
        });return b;
    }
};
struct Op{
    string s,t;vector<int> ord,I,J,inner;bool rung;
    array<unique_ptr<Rel>,2> rel;
    Rel& get(bool four);
};
struct Entry{Bits f,u;int card,w1,w2;};
struct Sym{vector<int> ports,ix,probe;};
#include <unordered_map>
struct Shape{
    string s;vector<int> o;int w,n4=0;vector<P> p;unordered_map<B,int> index;
    vector<Sym> sy;vector<Op> ops;deque<Entry> db;vector<vector<int>> buckets;
    int peakentries=0;
    B key(const P&a){B v=0;for(int i=0;i<2*w;i++)v=(v<<4)|a[i];return v;}
    int id(P a){int h=0,c[16]={};
        for(int i=0;i<2*w;i++){int x=a[i];if(!c[x])c[x]=++h;a[i]=c[x]-1;}
        return index.at(key(a));}
    int height(const P&a){return w?*max_element(a.begin(),a.begin()+2*w):-1;}
    void gen(P&a,int i,int h){
        if(i==w){p.push_back(a);return;}
        for(int x=0;x<=h;x++){
            if(i && o[i]==o[i-1] && x!=a[2*i-2])continue;
            int m=max(h,x+1);
            for(int y=0;y<=m;y++)if(y!=x){a[2*i]=x;a[2*i+1]=y;gen(a,i+1,max(m,y+1));}
        }
    }
    Shape(string t):s(t),o(owners(s)),w(o.size()){
        assert(w<=5);P a{};gen(a,0,0);
        sort(p.begin(),p.end(),[&](auto&a,auto&b){
            return height(a)!=height(b)?height(a)<height(b):a<b;});
        for(int i=0;i<(int)p.size();i++){index[key(p[i])]=i;n4+=height(p[i])<4;}
        buckets.resize(n4+1);
    }
    void makesym(){
        if(sy.size())return;
        vector<int> samples(n4);iota(samples.begin(),samples.end(),0);
        mt19937 gen(593);shuffle(samples.begin(),samples.end(),gen);
        samples.resize(min(48,n4));
        vector<int> v(w);iota(v.begin(),v.end(),0);
        do{
            bool ok=true;
            for(int i=0;i<w;i++)for(int j=0;j<i;j++)
                if((o[i]==o[j])!=(o[v[i]]==o[v[j]]))ok=false;
            if(!ok)continue;
            Sym z;z.ports=v;z.ix.resize(p.size());
            vector<int> inv(n4);
            for(int i=0;i<(int)p.size();i++){
                P a{};for(int j=0;j<w;j++)for(int e=0;e<2;e++)a[2*j+e]=p[i][2*v[j]+e];
                int k=id(a);z.ix[i]=k;if(i<n4)inv[k]=i;
            }
            for(int j:samples)z.probe.push_back(inv[j]);
            sy.push_back(move(z));
        }while(next_permutation(v.begin(),v.end()));
    }
    int orient(const Bits&f){
        makesym();int cand[120],n=sy.size();iota(cand,cand+n,0);
        for(int j=0;n>1 && j<(int)sy[0].probe.size();j++){
            int keep[120],m=0;
            for(int k=0;k<n;k++)if(has(f,sy[cand[k]].probe[j]))keep[m++]=cand[k];
            if(m){copy(keep,keep+m,cand);n=m;}
        }
        return cand[0];
    }
    void rotate(Bits&a,int k){
        if(!k)return;Bits b(a.size());each(a,[&](int i){put(b,sy[k].ix[i]);});a.swap(b);
    }
    // A table is indexed on one of its set bits. A subset of f must be
    // encountered in one of the corresponding buckets, or the empty bucket.
    Entry* admit(Bits f,Bits&u){
        int card=sizebits(f),nleft=sizebits(u);Entry*same=nullptr;
        auto bucket=[&](int b){
            for(int k:buckets[b]){
                if(!nleft)return;
                auto&e=db[k];if(e.card>card)continue;
                if((e.f[e.w1]&~f[e.w1]) || (e.f[e.w2]&~f[e.w2]))continue;
                bool sub=true;for(int l=0;l<(int)f.size();l++)if(e.f[l]&~f[l]){sub=false;break;}
                if(!sub)continue;
                if(e.card==card)same=&e;
                for(int l=0;l<(int)u.size();l++){
                    B x=u[l]&e.u[l];if(x){u[l]^=x;nleft-=wt(x);}
                }
            }
        };
        bucket(n4);if(nleft)each(f,[&](int j){if(nleft)bucket(j);});
        if(!nleft)return nullptr;
        if(same){for(int j=0;j<(int)u.size();j++)same->u[j]|=u[j];return same;}
        int anchor=n4,w1=0,w2=0,sc1=-1,sc2=-1;
        each(f,[&](int j){
            if(anchor==n4 || buckets[j].size()<buckets[anchor].size())anchor=j;
        });
        for(int j=0;j<(int)f.size();j++){
            int x=wt(f[j]);if(x>sc1){w2=w1;sc2=sc1;w1=j;sc1=x;}
            else if(x>sc2){w2=j;sc2=x;}
        }
        buckets[anchor].push_back(db.size());db.push_back({move(f),u,card,w1,w2});return &db.back();
    }
};
map<string,Shape> shapes;
Shape& S(string s){return shapes.try_emplace(s,s).first->second;}
Rel& Op::get(bool four){
    if(rel[four])return *rel[four];rel[four]=make_unique<Rel>();
    auto&r=*rel[four];auto&a=S(s);auto&b=S(t);
    int n=four?a.n4:a.p.size();
    for(int id=0;id<n;id++){
        auto&p=a.p[id];int ends[2][2]={};
        auto emit=[&](){
            P out{};for(int i=0;i<b.w;i++)for(int e=0;e<2;e++) {
                int j=ord[i];out[2*i+e]=j>=0?p[2*j+e]:ends[-1-j][e];}
            int z=b.id(out);assert(!four || z<b.n4);
            for(int l=r.off.back();l<(int)r.v.size();l++)if(r.v[l]==z)return;
            r.v.push_back(z);
        };
        int h=1+a.height(p),x=p[2*I[0]+1],u=p[2*I[0]];
        auto limit=[&](int h){return four?min(4,h+1):h+1;};
        auto neigh=[](int a,int b,int c){return (a==b)+(a==c)+(b==c)==1;};
        if(rung){
            int y=p[2*I[1]+1],v=p[2*I[1]];
            ends[0][0]=x;ends[1][0]=y;
            if(x!=y)for(int e=0;e<limit(h);e++)if(e!=x && neigh(u,y,e)){
                ends[0][1]=e;
                for(int f=0;f<limit(max(h,e+1));f++)if(f!=y && neigh(v,x,f)){
                    ends[1][1]=f;emit();}
            }
        }else{
            bool ok=true;for(int i:I)if(p[2*i+1]!=x)ok=false;
            ends[0][0]=ends[1][0]=x;
            if(ok && I.size()==1){
                for(int v=0;v<limit(h);v++)if(v!=u && v!=x){
                    ends[0][1]=u;ends[1][1]=v;emit();
                    ends[0][1]=v;ends[1][1]=u;emit();
                    ends[0][1]=v;ends[1][1]=v;emit();
                }
            }else if(ok && I.size()==2){
                int v=p[2*I[1]];for(int e=0;e<limit(h);e++)if(e!=x && neigh(u,v,e)){
                    ends[0][1]=e;emit();}
            }else if(ok && I.size()==3 && neigh(u,p[2*I[1]],p[2*I[2]]))emit();
        }
        r.off.push_back(r.v.size());
    }
    return r;
}
void makeops(Shape&a,int W){
    if(a.ops.size())return;
    for(int m=1;m<(1<<a.w);m++){
        int k=wt(m);if(k>3 || a.w+3-2*k>5)continue;
        vector<int>I;set<int>o;
        for(int i=0;i<a.w;i++)if(m>>i&1){I.push_back(i);o.insert(a.o[i]);}
        if(o.size()!=k)continue;auto l=layout(a.s,I);
        a.ops.push_back({a.s,l.t,l.ord,I,{},{},false});
    }
    if(W==6 && a.w==5)for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
        auto v=layout(a.s,{i});vector<int>J;
        for(int h=0;h<6;h++)if(v.ord[h]==j || v.ord[h]==-1)J.push_back(h);
        assert(J.size()==2);auto l=layout(v.t,J);
        for(int &h:l.ord)h=h<0?-2:(v.ord[h]<0?-1:v.ord[h]);
        a.ops.push_back({a.s,l.t,l.ord,{i,j},J,{i},true});
    }
}
struct Path{int parent;Op*op;int rot;};
vector<Path> paths;
struct Node{Shape*a;Entry*e;Bits delta;int path;};
void hit(int par,Op*op){
    vector<Path> hist{{par,op,0}};while(par>=0){hist.push_back(paths[par]);par=paths[par].parent;}
    reverse(hist.begin(),hist.end());vector<vector<int>> adj(1);vector<int>ports={0,0,0};string s="3";
    auto add=[&](const vector<int>&I){
        int n=adj.size();adj.emplace_back();for(int i:I){int u=ports.at(i);adj[u].push_back(n);adj[n].push_back(u);}
        auto l=layout(s,I);vector<int>q;for(int i:l.ord)q.push_back(i<0?n:ports[i]);ports=q;s=l.t;
    };
    for(auto h:hist)if(h.op){
        auto*p=h.op;if(p->rung){add(p->inner);add(p->J);}else add(p->I);
        if(h.rot){auto q=ports;auto&v=S(s).sy[h.rot].ports;
            for(int i=0;i<(int)v.size();i++)ports[i]=q[v[i]];}
    }
    assert(ports.empty());printf("HIT adjacency = [");
    for(auto&a:adj){assert(a.size()==3);sort(a.begin(),a.end());assert(a[0]!=a[1] && a[1]!=a[2]);
        printf("(%d,%d,%d),",a[0],a[1],a[2]);}puts("]");exit(0);
}
long rss(){rusage u{};getrusage(RUSAGE_SELF,&u);return u.ru_maxrss/1024;}
int main(int argc,char**argv){
    setvbuf(stdout,nullptr,_IOLBF,0);int W=atoi(argv[1]),seconds=atoi(argv[2]),mem=atoi(argv[3]);
    auto start=Clock::now();auto sec=[&](){return chrono::duration<double>(Clock::now()-start).count();};
    auto&root=S("3");Bits f((root.n4+63)/64),u((root.p.size()+63)/64);
    for(int i=0;i<(int)root.p.size();i++){auto&p=root.p[i];
        if((p[1]==p[3])+(p[1]==p[5])+(p[3]==p[5])==1){put(f,i);put(u,i);}}
    assert(sizebits(f)==3);
    auto*e=root.admit(f,u);deque<vector<Node>> layers(2);
    layers[1].push_back({&root,e,u,-1});
    uint64_t closed=0,empty=0,tried=0,feasible=0,rungs=0;size_t total=1;
    printf("width %d, five distinct ports: four=%d unrestricted=%zu\n",W,S("11111").n4,S("11111").p.size());
    for(int n=2;!layers[0].empty() || !layers[1].empty();n++){
        vector<Node> next;
        for(int macro=0;macro<=1;macro++){
            auto&src=layers[1-macro];for(size_t z=0;z<src.size();z++){
                if(z%16==0 && (sec()>seconds || rss()>mem)){
                    printf("BUDGET complete through order %d, partial order %d, macro=%d parent=%zu/%zu kept=%zu total=%zu time=%.2f RSS=%ld MiB\n",
                        n-1,n,macro,z,src.size(),next.size(),total,sec(),rss());
                    printf("attempts=%llu feasible=%llu feasible_rungs=%llu closures=%llu open_four_empty=%llu\n",
                        (unsigned long long)tried,(unsigned long long)feasible,(unsigned long long)rungs,
                        (unsigned long long)closed,(unsigned long long)empty);
                    for(auto&kv:shapes)if(kv.second.db.size())printf("shape %s exact table keys %zu\n",kv.first.c_str(),kv.second.db.size());
                    return 0;
                }
                Node&h=src[z];auto&a=*h.a;makeops(a,W);
                for(auto&op:a.ops)if(op.rung==bool(macro)){
                    tried++;auto&b=S(op.t);
                    auto u=op.get(false).image(h.delta,b.p.size());if(!sizebits(u))continue;
                    feasible++;rungs+=macro;
                    auto f=op.get(true).image(h.e->f,b.n4);
                    if(!b.w){closed++;if(!sizebits(f))hit(h.path,&op);continue;}
                    if(!sizebits(f))empty++;
                    int k=b.orient(f);b.rotate(f,k);b.rotate(u,k);
                    auto*e=b.admit(move(f),u);if(!e)continue;
                    int pi=paths.size();paths.push_back({h.path,&op,k});
                    next.push_back({&b,e,move(u),pi});
                }
            }
        }
        total+=next.size();printf("order %d new=%zu retained=%zu closures=%llu open_four_empty=%llu time=%.2f RSS=%ld MiB\n",
            n,next.size(),total,(unsigned long long)closed,(unsigned long long)empty,sec(),rss());
        layers.pop_front();layers.push_back(move(next));
    }
    printf("SATURATED width %d retained=%zu closures=%llu open_four_empty=%llu\n",W,total,(unsigned long long)closed,(unsigned long long)empty);
}
'''
def verify(adj):
    n = len(adj)
    assert all(len(set(a)) == 3 and i not in a and all(i in adj[j] for j in a)
               for i, a in enumerate(adj))
    def solve(cap):
        c = [-1]*n
        levels = [0]*(n+1)
        def dfs(i, h):
            levels[i] += 1
            if i == n:
                return tuple(c)
            for x in range(min(h+1,cap)):
                if any(c[j] == x for j in adj[i]):
                    continue
                c[i] = x
                if all(len({c[j] for j in adj[v]} - {-1}) <= 2 and
                       (-1 in {c[j] for j in adj[v]} or len({c[j] for j in adj[v]}) == 2)
                       for v in adj[i]):
                    a = dfs(i+1, max(h,x+1))
                    if a is not None:
                        return a
                c[i] = -1
            return None
        return dfs(0,0), levels
    bad, levels = solve(4)
    assert bad is None
    good, _ = solve(n)
    assert good and all(good[i] not in {good[j] for j in a} and len({good[j] for j in a}) == 2
                        for i,a in enumerate(adj))
    print("verified unrestricted colouring",good,"four DFS levels",levels)
with TemporaryDirectory(prefix="width6_") as tmp:
    p = Path(tmp)
    (p/"engine.cpp").write_text(source)
    subprocess.run(["g++","-std=c++17","-O3",str(p/"engine.cpp"),"-o",str(p/"engine")],check=True)
    job = subprocess.Popen([str(p/"engine"),"6","239","650"],stdout=subprocess.PIPE,text=True)
    for line in job.stdout:
        print(line,end="",flush=True)
        if line.startswith("HIT adjacency = "):
            import ast
            verify(ast.literal_eval(line.split(" = ",1)[1]))
    assert job.wait() == 0
```
