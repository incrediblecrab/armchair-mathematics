```python
from pathlib import Path
import subprocess, tempfile, time, zlib, base64

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t; using E=pair<int,int>; using I=long long;
int lo(U a){return __builtin_ctz(a);}
int pc(U a){return __builtin_popcount(a);}
U bit(int i){return 1u<<i;}
bool many(U a){return a&(a-1);}
struct G{
    int n=0; U a[26]={};
    void add(int u,int v){assert(u!=v && !(a[u]&bit(v)));a[u]|=bit(v);a[v]|=bit(u);}
    void del(int u,int v){assert(a[u]&bit(v));a[u]^=bit(v);a[v]^=bit(u);}
    vector<E> edges()const{
        vector<E> es;for(int u=0;u<n;u++)for(U s=a[u]&(~1u<<u);s;s&=s-1)es.emplace_back(u,lo(s));
        return es;
    }
    int port()const{for(int i=0;i<n;i++)if(pc(a[i])==2)return i;abort();}
};
int sub(G&g,E e){int p=g.n++;g.del(e.first,e.second);g.add(e.first,p);g.add(e.second,p);return p;}
G tri(G g){
    int p=g.port(),x=lo(g.a[p]),y=lo(g.a[p]&(g.a[p]-1)),a=g.n++,b=g.n++;
    g.del(p,x);g.del(p,y);g.add(p,a);g.add(p,b);g.add(a,b);g.add(a,x);g.add(b,y);return g;
}
G dia(G g){
    int q=g.port(),t=g.n++,a=g.n++,b=g.n++,p=g.n++;
    g.add(q,t);g.add(t,a);g.add(t,b);g.add(a,b);g.add(p,a);g.add(p,b);return g;
}
string enc(const G&g,const int *lab){
    string s(3*g.n,'_');for(int v=0;v<g.n;v++){
        U z=0;for(U f=g.a[v];f;f&=f-1)z|=bit(lab[lo(f)]);
        int k=3*lab[v];for(;z;z&=z-1)s[k++]='A'+lo(z);
    }return s;
}
G dec(const string&s){G g;g.n=s.size()/3;for(int i=0;i<g.n;i++)for(int j=0;j<3;j++)
    if(s[3*i+j]!='_')g.a[i]|=bit(s[3*i+j]-'A');return g;}
struct Canon{
    const G&g; bool orb; string best; int inv[26]={},idx[26][26]={},uf[32]={};
    int find(int i){while(i!=uf[i]){uf[i]=uf[uf[i]];i=uf[i];}return i;}
    void leaf(array<int,26> lab){
        for(int i=0;i<g.n;i++)--lab[i];
        string s=enc(g,lab.data());
        if(!orb){if(best.empty() || s<best)best=move(s);return;}
        if(best.empty()){best=s;for(int i=0;i<g.n;i++)inv[lab[i]]=i;return;}
        if(s!=best)return;
        int p[26];for(int i=0;i<g.n;i++)p[i]=inv[lab[i]];
        for(int i=0;i<g.n;i++)for(U f=g.a[i]&(~1u<<i);f;f&=f-1){
            int j=lo(f),x=find(idx[i][j]),y=find(idx[p[i]][p[j]]);
            if(x!=y)uf[max(x,y)]=min(x,y);
        }
    }
    void rec(array<int,26> c,int nc){
        int n=g.n;
        while(nc<n){
            unsigned keys[26];
            for(int i=0;i<n;i++){U f=g.a[i];int a=c[lo(f)];f&=f-1;
                int b=c[lo(f)];f&=f-1;int d=f?c[lo(f)]:0;
                if(a>b)swap(a,b);if(b>d)swap(b,d);if(a>b)swap(a,b);
                keys[i]=((((c[i]*32u+a)*32+b)*32+d)*32+i);}
            sort(keys,keys+n);unsigned last=~0u;int m=0;
            for(int i=0;i<n;i++){unsigned k=keys[i]>>5;if(k!=last){last=k;m++;}c[keys[i]&31]=m;}
            if(m==nc)break;nc=m;
        }
        if(nc==n){leaf(c);return;}
        U cells[27]={};for(int i=0;i<n;i++)cells[c[i]]|=bit(i);
        int m=n+1;U chosen=0;for(int i=1;i<=nc;i++){int k=pc(cells[i]);if(k>1 && k<m){m=k;chosen=cells[i];}}
        for(U f=chosen;f;f&=f-1){auto d=c;d[lo(f)]=nc+1;rec(d,nc+1);}
    }
    U run(){
        if(orb){int k=0;for(auto [i,j]:g.edges()){idx[i][j]=idx[j][i]=k;uf[k]=k;k++;}}
        pair<uint64_t,int> keys[26];
        for(int v=0;v<g.n;v++){U seen=bit(v),front=seen;uint64_t h=1;
            while(front){U reach=0;int t=0;for(U f=front;f;f&=f-1){U a=g.a[lo(f)];reach|=a;t+=pc(a&front);}
                h=h*257+pc(front)*8+t;front=reach&~seen;seen|=front;}
            keys[v]={h,v};}
        sort(keys,keys+g.n);array<int,26> c{};int m=0;
        for(int i=0;i<g.n;i++){if(!i || keys[i].first!=keys[i-1].first)m++;c[keys[i].second]=m;}
        rec(c,m);U r=0;if(orb)for(int i=0;i<(3*g.n)/2;i++)if(find(i)==i)r|=bit(i);
        return r;
    }
};
U reps(const G&g){return Canon{g,true}.run();}
string canon(const G&g){Canon c{g,false};c.run();return c.best;}
vector<G>C[19],A[20];
void generate(){
    int known[]={1,2,5,19,85,509,4060,41301};
    for(int n=4;n<=18;n+=2){
        set<string> out;auto emit=[&](G g){out.insert(canon(g));};
        if(n==4){G g;g.n=4;for(int i=0;i<4;i++)for(int j=0;j<i;j++)g.add(i,j);emit(g);}
        for(const G&h:C[n-2]){auto es=h.edges();for(int i=0;i<(int)es.size();i++)for(int j=0;j<i;j++){
            G g=h;int p=sub(g,es[i]),q=sub(g,es[j]);g.add(p,q);emit(g);}}
        for(const G&h:C[n-4])for(E e:h.edges()){
            G g=h;g.del(e.first,e.second);int x=g.n++,y=g.n++,a=g.n++,b=g.n++;
            g.add(e.first,x);g.add(e.second,y);g.add(x,a);g.add(x,b);g.add(y,a);g.add(y,b);g.add(a,b);emit(g);}
        if(n>=10)for(const G&h:A[n-5]){
            G g=h;int q=g.port(),p=g.n++,x=g.n++,y=g.n++,a=g.n++,b=g.n++;
            g.add(q,p);g.add(p,x);g.add(p,y);g.add(x,a);g.add(x,b);g.add(y,a);g.add(y,b);g.add(a,b);emit(g);}
        assert((int)out.size()==known[(n-4)/2]);for(auto&s:out)C[n].push_back(dec(s));
        if(n<18){
            auto&v=A[n+1];
            for(const G&h:C[n]){auto es=h.edges();for(U f=reps(h);f;f&=f-1){G g=h;sub(g,es[lo(f)]);v.push_back(g);}}
            for(const G&g:A[n-1])v.push_back(tri(g));
            for(const G&g:A[n-3])v.push_back(dia(g));
        }
    }
    int knownA[]={1,4,19,114,839,7618,83134};
    for(int i=0;i<7;i++)assert(A[5+2*i].size()==(unsigned)knownA[i]);
}
// Fixed black parent occupies bit n and does not contribute to weight.
struct DFS{
    int n,p;U nb[24],vbit[24],parent;
    DFS(const G&g,int port):n(g.n),p(port),parent(bit(n)){
        U used=bit(p),rem=(bit(n)-1)^used;
        nb[0]=g.a[p]|parent;vbit[0]=bit(p);
        for(int j=1;j<n;j++){
            int v=-1,score=-1;for(U s=rem;s;s&=s-1){
                int i=lo(s);int k=16*pc(g.a[i]&used);
                // Prefer a vertex that will close another local constraint soon.
                for(U z=g.a[i]&rem;z;z&=z-1)k+=pc(g.a[lo(z)]&used);
                if(k>score){score=k;v=i;}}
            nb[j]=g.a[v];vbit[j]=bit(v);used|=bit(v);rem^=bit(v);
        }
    }
    template<class F> bool dfs(int j,int k,U b,U w,U sat,F&visit){
        if(j==n){assert(k==0);return visit(b^parent,sat);}
        U v=vbit[j],a=nb[j],t;
        if(k>0){t=a&b;if(!many(t) && !(t&sat))
            if(dfs(j+1,k-1,b|v,w,t?(sat|v|t):sat,visit))return true;}
        if(k<n-j){t=a&w;if(!many(t) && !(t&sat))
            if(dfs(j+1,k,b,w|v,t?(sat|v|t):sat,visit))return true;}
        return false;
    }
    template<class F> void run(int col,int black,F&f){
        U v=bit(p);dfs(1,black-col,parent|(col?v:0),col?0:v,col?(v|parent):0,f);
    }
};
bool physical(const G&old,E e,U oldblack,int mid,int leaf,int col){
    G g=old;int p=g.port(),m=sub(g,e),l=g.n++,a=g.n++,b=g.n++,c=g.n++,d=g.n++;
    g.add(m,l);g.add(l,a);g.add(l,b);g.add(a,c);g.add(a,d);g.add(b,c);g.add(b,d);g.add(c,d);
    U B=oldblack|(mid?bit(m):0)|(leaf?(bit(l)|bit(c)|bit(d)):(bit(a)|bit(b)));
    if(g.n!=25 || pc(B)!=12 || bool(B&bit(p))!=bool(col))return false;
    for(int i=0;i<g.n;i++){if(pc(g.a[i])!=3-(i==p))return false;
        U same=g.a[i]&((B&bit(i))?B:~B);
        if(pc(same)+(i==p && col)>1)return false;}
    return true;
}
struct Stats{I arm=0,orbit=0,lift[4]={},end[4]={},physicalChecks=0;};
Stats stats[3];I leads=0;
void test(const G&g,int kind){
    auto &s=stats[kind];int p=g.port();U all=reps(g);auto es=g.edges();
    U miss[2]={all,all},fin[2];s.arm++;s.orbit+=pc(all);
    DFS old(g,p);
    for(int col=0;col<2;col++){
        auto visit=[&](U b,U sat){
            for(U f=miss[col];f;f&=f-1){
                int i=lo(f);auto [u,v]=es[i];U x=bit(u),y=bit(v);
                bool bu=b&x,bv=b&y;
                if(bu!=bv && (sat&x) && (sat&y))continue;
                int m=bu==bv?!bu:((sat&x)?bv:bu);
                // Independently expand the first twenty witnesses per category.
                if(s.physicalChecks<20){assert(physical(g,es[i],b,m,1-m,col));s.physicalChecks++;}
                miss[col]^=bit(i);
            }
            return !miss[col];
        };
        old.run(col,9,visit);
    }
    fin[0]=miss[0];fin[1]=miss[1];
    for(U f=miss[0]|miss[1];f;f&=f-1){
        int i=lo(f);G h=g;int m=sub(h,es[i]),l=h.n++;h.add(m,l);DFS shortGraph(h,p);
        for(int col=0;col<2;col++)if(miss[col]&bit(i)){
            auto visit=[&](U b,U){
                assert(physical(g,es[i],b&(bit(19)-1),bool(b&bit(m)),bool(b&bit(l)),col));
                s.physicalChecks++;fin[col]^=bit(i);return true;
            };
            shortGraph.run(col,10,visit);
        }
    }
    for(U f=all;f;f&=f-1){U h=bit(lo(f));
        s.lift[!(miss[0]&h)+2*!(miss[1]&h)]++;
        s.end[!(fin[0]&h)+2*!(fin[1]&h)]++;
        if((fin[0]&fin[1])&h){
            if(leads++<30){int id[26];for(int i=0;i<26;i++)id[i]=i;
                auto [u,v]=es[lo(h)];cout<<"DOUBLE MISS old="<<enc(g,id)<<" edge="<<u<<","<<v<<endl;}
        }
    }
}
void print(int k,int index){
    auto&s=stats[k];cout<<"kind="<<k<<" stop="<<index<<" arms="<<s.arm<<" orbits="<<s.orbit
    <<" lift[neither,W,B,both]=";for(I a:s.lift)cout<<a<<",";
    cout<<" final=";for(I a:s.end)cout<<a<<",";
    cout<<" expanded checks="<<s.physicalChecks<<endl;
}
int main(int argc,char**argv){
    generate();cout<<"regenerated all kernels and smaller arms"<<endl;
    int start=argc>1?atoi(argv[1]):0,stop=argc>2?atoi(argv[2]):41301;
    for(int k=0;k<3;k++){
        if(k && start)continue;
        int lim=k==0?min(41301,stop):k==1?A[17].size():A[15].size();
        for(int i=k?0:start;i<lim;i++){
            if(!k){const G&h=C[18][i];auto es=h.edges();
                for(U f=reps(h);f;f&=f-1){G g=h;sub(g,es[lo(f)]);test(g,k);}}
            else if(k==1)test(tri(A[17][i]),k);
            else test(dia(A[15][i]),k);
            if(!k && (i+1)%2000==0)print(k,i+1);
        }
        print(k,lim);
    }
    cout<<"double misses="<<leads<<endl;
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"run.cpp").write_text(src)
    subprocess.run(["g++","-O3","-march=native","-std=c++17","run.cpp","-o","run"],cwd=p,check=True)
    t=time.monotonic()
    try:
        r=subprocess.run(["./run"],cwd=p,capture_output=True,text=True,timeout=273)
        print(r.stdout, r.stderr, "exit",r.returncode, "seconds",round(time.monotonic()-t,2))
        failed=r.returncode!=0
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b'').decode(),(e.stderr or b'').decode(),"TIME LIMIT")
        failed=True
    if failed:
        print("Self-contained source for restart:",base64.b85encode(zlib.compress(src.encode(),9)).decode())
```
