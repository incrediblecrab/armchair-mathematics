```python
from pathlib import Path
import base64, bz2, subprocess, tempfile

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=unsigned;
using LL=long long;
constexpr int L=18;
int pc(U t){return __builtin_popcount(t);}
int ix(U t){assert(t);return __builtin_ctz(t);}
struct Map{
    int n=0,d[L]{};
    signed char r[2][L][L];
    Map(){memset(r,-1,sizeof r);}
    void face(int a,int b,int c,bool add){
        for(int i=0;i<3;i++){
            if(add){
                assert(r[0][a][b]<0 && r[1][a][c]<0);
                r[0][a][b]=c;r[1][a][c]=b;++d[a];
            }else{
                assert(r[0][a][b]==c && r[1][a][c]==b);
                r[0][a][b]=r[1][a][c]=-1;--d[a];
            }
            int q=a;a=b;b=c;c=q;
        }
    }
};
Map decode(int n,const string&s){
    Map g;g.n=n;int p=0;
    for(int u=0;u<n;u++){
        int d=g.d[u]=s[p++];
        for(int i=0;i<d;i++){
            int b=s[p+i],c=s[p+(i+1)%d];g.r[0][u][b]=c;g.r[1][u][c]=b;
        }
        p+=d;
    }
    assert(p==int(s.size()));return g;
}
string rooted(const Map &g,int u,int v,int dir,int *seq){
    int id[L],start[L],len=1;
    fill(id,id+g.n,-1);seq[0]=u;id[u]=0;start[u]=v;
    string s;s.reserve(7*g.n-12);
    for(int j=0;j<len;j++){
        int a=seq[j],b=start[a];s.push_back(g.d[a]);
        do{
            if(id[b]<0){id[b]=len;seq[len++]=b;start[b]=a;}
            s.push_back(id[b]);b=g.r[dir][a][b];
        }while(b!=start[a]);
    }
    assert(len==g.n);return s;
}
int root(int *p,int u){while(p[u]!=u)u=p[u];return u;}
bool accepted(const Map &g,int z,int keep,string &best,U &orb){
    // A canonical deletion contracts the root to the first chord-free
    // vertex of its oriented link. For degree 3, just remove the root.
    int d=g.d[z],par[L],base[L],seq[L];U sig=~0u,ears=0;
    U link=0;
    for(int a=0;a<g.n;a++)if(g.r[0][z][a]>=0)link|=1u<<a;
    if(keep>=0 && d>3){
        for(U t=link;t;t&=t-1){
            int a=ix(t),k=0;
            for(U q=link;q;q&=q-1)k+=g.r[0][a][ix(q)]>=0;
            if(k==2)ears|=1u<<a;
        }
        assert(ears);if(!(ears&(1u<<keep)))return false;
    }
    auto signature=[&](int a,int b,int dir){
        U s=0;int x=b;
        do{s=(s<<5)+g.d[x];x=g.r[dir][a][x];}while(x!=b);
        return s;
    };
    best.clear();
    for(U t=link;t;t&=t-1)for(int dir=0;dir<2;dir++){
        int a=ix(t);
        if(ears){
            int b=a;while(!(ears&(1u<<b)))b=g.r[dir][z][b];
            if(b!=keep)continue;
        }
        U s=signature(z,a,dir);if(s>sig)continue;
        string k=rooted(g,z,a,dir,seq);
        if(s<sig || best.empty() || k<best){
            best=move(k);sig=s;copy(seq,seq+g.n,base);
        }
    }
    assert(!best.empty());iota(par,par+g.n,0);
    for(int a=0;a<g.n;a++)if(g.d[a]==d)
    for(int b=0;b<g.n;b++)if(g.r[0][a][b]>=0)
    for(int dir=0;dir<2;dir++){
        U s=signature(a,b,dir);if(s<sig)return false;if(s>sig)continue;
        string k=rooted(g,a,b,dir,seq);
        if(k<best)return false;
        if(k==best)for(int j=0;j<g.n;j++){
            int x=root(par,base[j]),y=root(par,seq[j]);par[y]=x;
        }
    }
    orb=0;U seen=0;
    for(int a=0;a<g.n;a++){
        U b=1u<<root(par,a);if(!(b&seen)){seen|=b;orb|=1u<<a;}
    }
    return true;
}
template<class F> void children(const Map &g,F visit){
    unordered_set<string> siblings;
    for(int u=0;u<g.n;u++)
    for(int a=0;a<g.n;a++)if(g.r[0][u][a]>=0){
        int x[4]={a};for(int j=1;j<4;j++)x[j]=g.r[0][u][x[j-1]];
        for(int d=3;d<=5 && d-1<=g.d[u];d++){
            if(d==3 && (u>a || u>x[1]))continue;
            bool ok=true;
            for(int i=0;i<g.n;i++)
                if(g.d[i]+(i==u)*(4-d)+(i==a || i==x[d-2])<d){ok=false;break;}
            if(!ok)continue;
            Map h=g;int z=h.n++;
            for(int j=0;j<d-2;j++)h.face(u,x[j],x[j+1],false);
            for(int j=0;j<d-2;j++)h.face(z,x[j],x[j+1],true);
            h.face(u,a,z,true);h.face(u,z,x[d-2],true);
            string k;U o;
            if(accepted(h,z,u,k,o) && siblings.insert(k).second)visit(h,k,o);
        }
    }
}
LL ch[32][32];
struct Stats{LL spheres=0,disks=0,masks=0,states=0,witnesses=0,univ=0;int peak=0;};
Stats stat[L];int maxBase;
struct Chart{U rainbow=0,def=0;array<U,4> c{};};
struct Disk{
    int n,f=0,kmin,local=0;U adj[L]{},inc[L]{},tri[32]{},full,all;
    vector<U> done;vector<Chart> charts;Stats &st;
    Disk(const Map &g,int h):n(g.n-1),kmin(max(0,16-n)),st(stat[n]){
        int id[L],p=0;for(int a=0;a<g.n;a++)if(a!=h)id[a]=p++;
        for(int a=0;a<g.n;a++)if(a!=h)
        for(int b=0;b<g.n;b++)if(b!=h && g.r[0][a][b]>=0){
            adj[id[a]]|=1u<<id[b];int c=g.r[0][a][b];
            if(c!=h && a<b && a<c){
                U q=tri[f]=(1u<<id[a])|(1u<<id[b])|(1u<<id[c]);
                for(;q;q&=q-1)inc[ix(q)]|=1u<<f;
                ++f;
            }
        }
        assert(f==2*g.n-4-g.d[h]);full=(1u<<f)-1;all=(1u<<n)-1;
    }
    int seen(U a,const array<U,4>&c)const{
        return bool(a&c[0])+bool(a&c[1])+bool(a&c[2])+bool(a&c[3]);
    }
    U deficient(const array<U,4>&c)const{
        U d=0;for(int v=0;v<n;v++)if(seen(adj[v],c)<min(3,pc(adj[v])))d|=1u<<v;
        return d;
    }
    struct Search{
        const Disk&g;U must,edge[L]{},fin[L]{},pen[L]{};
        array<U,4> col{},ans{};int order[L],best=100,trials=0,limit;
        Search(const Disk&g,U B,U must,int lim):g(g),must(must),limit(lim){
            auto clique=[&](U a){for(U z=a;z;z&=z-1)edge[ix(z)]|=a^(z&-z);};
            if(B==g.full)copy(g.adj,g.adj+g.n,edge);
            else for(U z=B;z;z&=z-1)clique(g.tri[ix(z)]);
            for(U z=must;z;z&=z-1){U a=g.adj[ix(z)];if(pc(a)<=3)clique(a);}
            U used=0;
            for(int i=0;i<g.n;i++){
                int score=-1,v=-1;
                for(U z=g.all^used;z;z&=z-1){
                    int w=ix(z),s=32*pc(edge[w]&used)+pc(edge[w]);
                    if(s>score){score=s;v=w;}
                }
                order[i]=v;used|=1u<<v;
                for(U z=must;z;z&=z-1){
                    int w=ix(z);U a=g.adj[w];
                    if(pc(a)>3 && (a&(1u<<v))){
                        int left=pc(a&~used);
                        if(left==0)fin[i]|=1u<<w;
                        if(left==1)pen[i]|=1u<<w;
                    }
                }
            }
        }
        bool rec(int i,int colors){
            if(i==g.n){
                U d=g.deficient(col);assert(!(d&must));++trials;
                if(pc(d)<best){best=pc(d);ans=col;}
                return best<=1 || trials>=limit;
            }
            int v=order[i];U b=1u<<v;
            for(int c=0;c<min(4,colors+1);c++)if(!(col[c]&edge[v])){
                col[c]|=b;bool ok=true;
                for(U z=fin[i]|pen[i];z;z&=z-1){
                    int w=ix(z);if(g.seen(g.adj[w],col)<2+int((fin[i]>>w)&1)){ok=false;break;}
                }
                if(ok && rec(i+1,max(colors,c+1)))return true;
                col[c]^=b;
            }
            return false;
        }
        bool solve(){rec(0,0);return best!=100;}
    };
    void verify(U B,const Chart &w)const{
        int color[48],deg[48]{},neighborColors[48]{},p=n;
        fill(color,color+48,-1);
        for(int c=0;c<4;c++)for(U z=w.c[c];z;z&=z-1){
            int v=ix(z);assert(v<n && color[v]<0);color[v]=c;
        }
        for(int v=0;v<n;v++){
            assert(color[v]>=0);
            for(U z=adj[v];z;z&=z-1){neighborColors[v]|=1<<color[ix(z)];++deg[v];}
            assert(bool(w.def&(1u<<v))==(pc(neighborColors[v])<min(3,deg[v])));
        }
        for(int j=0;j<f;j++){
            U m=0;for(U z=tri[j];z;z&=z-1)m|=1u<<color[ix(z)];
            assert((pc(m)==3)==bool(w.rainbow&(1u<<j)));
            if(B&(1u<<j)){
                assert(pc(m)==3);color[p]=ix(15^m);deg[p]=3;neighborColors[p]=m;
                for(U z=tri[j];z;z&=z-1){int v=ix(z);++deg[v];neighborColors[v]|=1<<color[p];}
                ++p;
            }
        }
        for(int v=0;v<p;v++)assert(pc(neighborColors[v])>=min(3,deg[v]));
    }
    void close(U B){
        for(U p:done)if(!(B&~p))return;
        done.erase(remove_if(done.begin(),done.end(),[&](U p){return !(p&~B);}),done.end());
        done.push_back(B);
    }
    bool cover(U B){
        if(pc(B)<kmin)return true;
        for(U p:done)if(!(B&~p))return true;
        ++st.states;++local;
        U must=0;for(int v=0;v<n;v++)if(!(inc[v]&B))must|=1u<<v;
        Chart w;bool found=false;
        for(const auto &q:charts)if(!(B&~q.rainbow) && !(must&q.def)){
            w=q;found=true;break;
        }
        if(!found){
            Search strong(*this,B,all,1);
            if(strong.solve()){w.c=strong.ans;if(B==full)++st.univ;}
            else{
                Search exact(*this,B,must,24);
                if(!exact.solve()){
                    cout<<"CANDIDATE base="<<n<<" selected="<<B<<endl;
                    vector<vector<int>> a(n+pc(B));
                    for(int i=0;i<n;i++)for(U z=adj[i];z;z&=z-1)a[i].push_back(ix(z));
                    int p=n;for(U t=B;t;t&=t-1,++p)for(U z=tri[ix(t)];z;z&=z-1){
                        a[p].push_back(ix(z));a[ix(z)].push_back(p);
                    }
                    for(int i=0;i<(int)a.size();i++){cout<<i<<":";for(int j:a[i])cout<<" "<<j;cout<<endl;}
                    return false;
                }
                w.c=exact.ans;w.def=deficient(w.c);assert(w.def);
            }
            for(int j=0;j<f;j++)if(seen(tri[j],w.c)==3)w.rainbow|=1u<<j;
            ++st.witnesses;if(w.def)charts.push_back(w);
        }
        verify(B,w);
        if(!w.def){close(w.rainbow);return true;}
        vector<U> sub;
        for(U z=w.def;z;z&=z-1){
            U q=B&~inc[ix(z)];assert(q!=B);
            if(pc(q)>=kmin)sub.push_back(q);
        }
        sort(sub.begin(),sub.end(),[](U a,U b){return pc(a)>pc(b);});
        for(U q:sub)if(!cover(q))return false;
        close(B);return true;
    }
};
void run(const Map&g,U orb){
    int b=g.n-1;auto &s=stat[b];++s.spheres;
    for(U z=orb;z;z&=z-1){
        Disk d(g,ix(z));if(d.f<d.kmin)continue;
        ++s.disks;for(int k=d.kmin;k<=d.f;k++)s.masks+=ch[d.f][k];
        if(!d.cover(d.full))exit(3);
        s.peak=max(s.peak,d.local);
    }
    if(b<maxBase)children(g,[](const Map&h,const string&,U o){run(h,o);});
}
int main(int argc,char**argv){
    assert(argc==4);
    maxBase=atoi(argv[1]);int lo=atoi(argv[2]),hi=atoi(argv[3]);
    assert(maxBase>=12 && maxBase<=16 && lo>=0 && lo<hi && hi<=49566);
    LL known[]={1,1,2,5,14,50,233,1249,7595,49566,339722,2406841,17490241,129664753};
    for(int i=0;i<32;i++){
        ch[i][0]=ch[i][i]=1;for(int j=1;j<i;j++)ch[i][j]=ch[i-1][j-1]+ch[i-1][j];
    }
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    Map t;t.n=4;t.face(0,1,2,true);t.face(0,3,1,true);t.face(0,2,3,true);t.face(1,3,2,true);
    int seq[L];vector<string> level={rooted(t,0,1,0,seq)};
    for(int n=4;n<13;n++){
        vector<string> next;
        for(auto &k:level)children(decode(n,k),[&](const Map&,const string&s,U){next.push_back(s);});
        sort(next.begin(),next.end());
        assert(adjacent_find(next.begin(),next.end())==next.end());
        assert(next.size()==size_t(known[n+1-4]));
        level=move(next);
    }
    cout<<"READY roots="<<level.size()<<" seconds="<<sec()<<endl;
    for(int i=lo;i<hi;i++){
        Map g=decode(13,level[i]);U o;string k;
        bool ok=accepted(g,0,-1,k,o);assert(ok && k==level[i]);run(g,o);
        if((i+1-lo)%4000==0 || i+1==hi){
            for(int b=12;b<=maxBase;b++){
                auto&s=stat[b];
                cout<<(i+1==hi?"PASS":"PREFIX")<<" "<<b<<" "<<lo<<" "<<i+1<<" "
                    <<s.spheres<<" "<<s.disks<<" "<<s.masks<<" "<<s.states<<" "<<s.witnesses<<" "
                    <<s.univ<<" "<<s.peak<<" "<<sec()<<endl;
            }
        }
    }
    if(lo==0 && hi==49566){
        for(int b=12;b<=maxBase;b++)assert(stat[b].spheres==known[b+1-4]);
        assert(stat[12].disks==633015 && stat[12].masks==137733490028LL && stat[12].univ==565938);
    }
}
'''
with tempfile.TemporaryDirectory(prefix="guard_",dir=".") as name:
    work=Path(name).resolve()
    (work/"test.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","-mpopcnt","test.cpp","-o","test"],cwd=work,check=True)
    print("base lo hi sphere_types eligible_disks masks states witnesses root_universal peak seconds",flush=True)
    try:
        p=subprocess.run([str(work/"test"),"14","0","49566"],cwd=work,timeout=281)
        print("returncode",p.returncode,flush=True)
    except subprocess.TimeoutExpired:
        print("Only the printed prefixes passed.",flush=True)
    print("portable source (bz2 + base64):",base64.b64encode(bz2.compress(src.encode())).decode(),flush=True)
```
