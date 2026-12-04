```python
import itertools as it
import shutil
import subprocess
import tempfile
from pathlib import Path
import networkx as nx

K = nx.Graph([(0, 1)])
for w, (a, b) in enumerate([(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 4):
    K.add_edges_from([(a, w), (w, b)])
H = K.copy()
nx.add_cycle(H, range(9, 14))
hs = [(i, i + 5) for i in range(4, 9)]
H.add_edges_from(hs)
J = nx.Graph()
for vs in [(0, 1, 2), (5, 8, 9), (3, 6, 4, 7)]:
    nx.add_cycle(J, vs)
js = [(0, 3), (1, 4), (2, 5), (6, 8), (7, 9)]
J.add_edges_from(js)
shores = []
for name, g, es in [('H', H, hs), ('J', J, js)]:
    for cut in it.combinations(range(5), 3):
        q = g.copy()
        q.remove_edges_from(es[i] for i in cut)
        if nx.is_connected(q):
            shores.append((name + ''.join(map(str, cut)), q))
for name, base, v in [('PT', nx.cycle_graph(5), 0), ('K02T', K, 4), ('K23T', K, 8)]:
    g = base.copy()
    t = len(g)
    nx.add_cycle(g, [t, t+1, t+2])
    g.add_edge(v, t)
    shores.append((name, g))
data = [str(len(shores))]
for name, g in shores:
    data.append(f"{name} {len(g)} {g.number_of_edges()}")
    data.extend(f"{a} {b}" for a, b in g.edges())

src = r'''
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using B=vector<U>;
using Six=array<int,6>;
constexpr int N=124432,W=(N+63)/64,D=2985984;
const int pw[]={248832,20736,1728,144,12,1};
vector<int> idx(D,-1),raw,revmap,sm[5];
vector<Six> row;
int A[12],E[12],pd[4][4],ii[15],jj[15],ei[6][6];
vector<array<int,4>> pred[15];
vector<B> cyl,eqmask,root,L,R;
vector<string> names;
vector<int> origin;
vector<Six> orderOf;
map<U,vector<int>> byhash;
int orbitroot[21];
inline void setbit(B& b,int i){b[i>>6]|=1ULL<<(i&63);}
inline bool has(const B& b,int i){return (b[i>>6]>>(i&63))&1;}
int sizeB(const B& b){int n=0;for(U u:b)n+=__builtin_popcountll(u);return n;}
B movebits(const B& b,const vector<int>& p){
    B z(W);
    for(int k=0;k<W;k++)for(U u=b[k];u;u&=u-1)setbit(z,p[64*k+__builtin_ctzll(u)]);
    return z;
}
bool sub(const B& a,const B& b){for(int i=0;i<W;i++)if(a[i]&~b[i])return false;return true;}
bool hits(const B& a,const B& b){for(int i=0;i<W;i++)if(a[i]&b[i])return true;return false;}
U hashB(const B& a){U h=1469598103934665603ULL;for(U x:a)h=(h^x)*1099511628211ULL;return h;}
int addL(B a,int h,Six p){
    auto &v=byhash[hashB(a)];
    for(int x:v)if(L[x]==a)return x;
    int x=L.size();v.push_back(x);origin.push_back(h);orderOf.push_back(p);
    R.push_back(movebits(a,revmap));L.push_back(move(a));return x;
}
void setup(){
    int k=0;for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b)A[k]=a,E[k]=b,pd[a][b]=k++;
    int act[24][12];array<int,4> p={0,1,2,3};k=0;
    do{for(int j=0;j<12;j++)act[k][j]=pd[p[A[j]]][p[E[j]]];k++;}while(next_permutation(p.begin(),p.end()));
    for(int v=0;v<D;v++)if(idx[v]<0){
        Six d;for(int j=0;j<6;j++)d[j]=(v/pw[j])%12;
        int n=row.size();row.push_back(d);raw.push_back(v);
        for(auto &a:act){
            int t=0;for(int s:d)t=12*t+a[s];
            assert(idx[t]==-1||idx[t]==n);idx[t]=n;
        }
    }
    assert(row.size()==N);
    for(int q=0;q<N;q++){
        int v=0;for(int s:row[q])v=12*v+pd[E[s]][A[s]];revmap.push_back(idx[v]);
        for(int i=0;i<5;i++)sm[i].push_back(idx[raw[q]+(row[q][i+1]-row[q][i])*(pw[i]-pw[i+1])]);
    }
    k=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
        int r=k++;ii[r]=i;jj[r]=j;ei[i][j]=ei[j][i]=r;
        eqmask.emplace_back(W);
        auto &v=pred[r];v.resize(W*64,{N,N,N,N});
        vector<pair<int,int>> old[12][12];
        for(int u=0;u<12;u++)for(int t=0;t<12;t++){
            int b=A[u],x=E[u],d=A[t],y=E[t];
            if(b==d)continue;
            for(int a=0;a<4;a++)for(int c=0;c<4;c++)
                if(a!=b&&c!=d&&__builtin_popcount((1<<a)|(1<<d)|(1<<x))==2&&
                   __builtin_popcount((1<<c)|(1<<b)|(1<<y))==2)
                    old[u][t].emplace_back(pd[a][b],pd[c][d]);
            assert(old[u][t].size()==4);
        }
        for(int q=0;q<N;q++){
            int u=row[q][i],t=row[q][j],n=0;
            if(A[u]==A[t])setbit(eqmask[r],q);
            for(auto [s,z]:old[u][t])v[q][n++]=idx[raw[q]+(s-u)*pw[i]+(z-t)*pw[j]];
        }
    }
    Six p6={0,1,2,3,4,5};
    do{
        if(p6[0]>p6[1]||p6[2]>p6[3]||p6[4]>p6[5]||p6[0]>p6[2]||p6[2]>p6[4])continue;
        B b(W,~0ULL);if(N%64)b.back()=(1ULL<<(N%64))-1;
        for(int i=0;i<6;i+=2)for(int j=0;j<W;j++)b[j]&=~eqmask[ei[p6[i]][p6[i+1]]][j];
        assert(sizeB(b)==52490);cyl.push_back(move(b));
    }while(next_permutation(p6.begin(),p6.end()));
    assert(cyl.size()==15);
}
struct Shore{
    int n,m;vector<vector<int>> adj;vector<int> ports,ord,c;vector<vector<array<int,3>>> done;
    B ans=B(W);
    int opts[6][2];
    void emit(int j,int v){
        if(j==6){setbit(ans,idx[v]);return;}
        for(int t:opts[j])emit(j+1,v*12+t);
    }
    void visit(int i,int hi){
        if(i==n){
            for(int j=0;j<6;j++){
                int v=ports[j],a=c[adj[v][0]],b=c[adj[v][1]],k=0;
                for(int y=0;y<4;y++)if(y!=c[v]&&__builtin_popcount((1<<a)|(1<<b)|(1<<y))==2)
                    opts[j][k++]=pd[c[v]][y];
                assert(k==2);
            }
            emit(0,0);return;
        }
        int v=ord[i];
        for(int x=0;x<min(4,hi+2);x++){
            bool ok=true;for(int a:adj[v])if(c[a]==x)ok=false;
            if(!ok)continue;
            c[v]=x;
            for(auto s:done[i])if(__builtin_popcount((1<<c[s[0]])|(1<<c[s[1]])|(1<<c[s[2]]))!=2)ok=false;
            if(ok)visit(i+1,max(x,hi));c[v]=-1;
        }
    }
    void read(){
        string s;cin>>s>>n>>m;names.push_back(s);adj.resize(n);
        while(m--){int a,b;cin>>a>>b;adj[a].push_back(b);adj[b].push_back(a);}
        for(int i=0;i<n;i++)if(adj[i].size()==2)ports.push_back(i);
        assert(ports.size()==6);c.assign(n,-1);
        vector<int> used(n),pos(n);
        for(int i=0;i<n;i++){
            int v=-1,bs=-1;
            for(int a=0;a<n;a++)if(!used[a]){
                int sc=0;for(int b:adj[a]){
                    sc+=10*used[b];if(adj[b].size()==3){
                        int k=0;for(int u:adj[b])k+=used[u];sc+=100*(k==2);
                    }
                }
                sc+=adj[a].size();if(sc>bs)bs=sc,v=a;
            }
            used[v]=1;pos[v]=i;ord.push_back(v);
        }
        done.resize(n);
        for(auto a:adj)if(a.size()==3)done[max({pos[a[0]],pos[a[1]],pos[a[2]]})].push_back({a[0],a[1],a[2]});
        visit(0,-1);root.push_back(move(ans));
    }
};
unsigned char unp[256][8],f[W*64+1];
void unpack(const B& a){
    auto p=(const unsigned char*)a.data();
    for(int i=0;i<W*8;i++)memcpy(f+8*i,unp[p[i]],8);
    f[N]=0;
}
B image(int r){
    B b(W);auto out=(unsigned char*)b.data();auto p=pred[r].data();
    for(int i=0;i<W*8;i++){
        unsigned z=0;
        for(int j=0;j<8;j++,p++)z|=unsigned(f[(*p)[0]]|f[(*p)[1]]|f[(*p)[2]]|f[(*p)[3]])<<j;
        out[i]=z;
    }
    return b;
}
struct Node{B b;int h,parent,r,depth;};
vector<Node> nodes;
struct Entry{int id,sz;};vector<Entry> group[15];
void indexB(const B& a,int id,int sz){
    for(int r=0;r<15;r++)if(!hits(a,eqmask[r]))group[r].push_back({id,sz});
}
int covered(const B& a,int r,int sz){
    if(sz>=52490)for(auto &b:cyl)if(sub(b,a))return 1;
    for(auto e:group[r])if(e.sz<=sz&&sub(e.id<0?L[~e.id]:nodes[e.id].b,a))return e.id<0?2:3;
    return 0;
}
void word(int k){
    if(nodes[k].parent<0){cout<<names[nodes[k].h];return;}
    word(nodes[k].parent);cout<<" "<<ii[nodes[k].r]<<jj[nodes[k].r];
}
int main(){
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    setup();
    for(int i=0;i<256;i++)for(int j=0;j<8;j++)unp[i][j]=(i>>j)&1;
    int ns;cin>>ns;for(int i=0;i<ns;i++){Shore s;s.read();}
    const int sizes[]={37483,48513,34756,48513,39612,37196,37483,48378,39612,34756,
                       9790,9790,10760,10760,9790,10760,10760,9790,4508,20856,22279};
    for(int i=0;i<ns;i++)assert(sizeB(root[i])==sizes[i]);
    Six id={0,1,2,3,4,5};vector<int> base;
    for(int h=0;h<ns;h++){
        int a=L.size();orbitroot[h]=addL(root[h],h,id);
        if(orbitroot[h]<a)continue;
        base.push_back(h);
        for(int q=a;q<(int)L.size();q++)for(int j=0;j<5;j++){
            Six p=orderOf[q];swap(p[j],p[j+1]);addL(movebits(L[q],sm[j]),h,p);
        }
        cout<<"orbit "<<names[h]<<": "<<L.size()-a<<endl;
    }
    cout<<"distinct orientations "<<L.size()<<"; seed classes "<<base.size()<<"; setup seconds "<<sec()<<endl;
    for(int h:base)nodes.push_back({root[h],h,-1,-1,0});
    for(int i=0;i<(int)L.size();i++)indexB(L[i],~i,sizeB(L[i]));
    for(int h:base)for(const auto &b:R)assert(hits(root[h],b));
    long long edges=0,closures=base.size()*R.size(),prunes[4]={};
    int depth=-1;unsigned long long depthStart=0;
    for(int k=0;k<(int)nodes.size();k++){
        const int d=nodes[k].depth,h=nodes[k].h;
        if(d!=depth){
            if(depth>=0)cout<<"depth "<<depth<<" parents completed "<<k-depthStart
                <<" cumulative edges "<<edges<<" cumulative admitted "<<nodes.size()
                <<" pruned(cyl,seed,earlier) "<<prunes[1]<<","<<prunes[2]<<","<<prunes[3]<<endl;
            depth=d;depthStart=k;
        }
        if(sec()>243 || nodes.size()>13000){
            cout<<"LIMIT: expanded "<<k<<", next depth "<<d<<", queued "<<nodes.size()-k
                <<", edges "<<edges<<", genuine closure tests "<<closures<<", seconds "<<sec()<<endl;
            for(int q=k;q<min(k+4,(int)nodes.size());q++){word(q);cout<<" size "<<sizeB(nodes[q].b)<<endl;}
            return 0;
        }
        unpack(nodes[k].b);
        for(int r=0;r<15;r++){
            edges++;B y=image(r);int sz=sizeB(y),why=covered(y,r,sz);
            if(why){prunes[why]++;continue;}
            for(int j=0;j<(int)R.size();j++){
                closures++;if(!hits(y,R[j])){
                    cout<<"FAILED FOUR: ";word(k);cout<<" "<<ii[r]<<jj[r]<<" | "<<names[origin[j]]<<" tracks carry right ports";
                    for(int t:orderOf[j])cout<<" "<<t;cout<<endl;return 0;
                }
            }
            int q=nodes.size();indexB(y,q,sz);nodes.push_back({move(y),h,k,r,d+1});
        }
    }
    cout<<"SATURATED: expanded "<<nodes.size()<<" max depth "<<depth<<" edges "<<edges<<" genuine closure tests "
        <<closures<<" pruned(cyl,seed,earlier) "<<prunes[1]<<","<<prunes[2]<<","<<prunes[3]
        <<" seconds "<<sec()<<endl;
}
'''
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p / "search.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc, "-O3", "-march=native", "-std=c++17", str(p/"search.cpp"), "-o", str(p/"search")], check=True)
    subprocess.run([str(p/"search")], input="\n".join(data)+"\n", text=True, check=True)
```
