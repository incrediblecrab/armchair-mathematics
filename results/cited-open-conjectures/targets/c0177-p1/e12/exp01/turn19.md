```python
from pathlib import Path
from itertools import combinations, permutations
from collections import Counter
import ctypes as C
import tempfile, subprocess, time
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool

# Permit D on every port. Subtract verified products of piece domains from
# the space of layouts; an empty remainder, not an unsuccessful restricted
# colouring query, is what certifies a whole orbit.
src=r'''
#include <bits/stdc++.h>
using namespace std;
namespace exp19 {
using U=unsigned;
int lo(U a){return __builtin_ctz(a);}
int pc(U a){return __builtin_popcount(a);}
struct G{
 int n=0;array<U,20>a{};
 void e(int x,int y){assert(x!=y&&!(a[x]>>y&1));a[x]|=1u<<y;a[y]|=1u<<x;}
 void d(int x,int y){a[x]^=1u<<y;a[y]^=1u<<x;}
 int root()const{for(int j=0;j<n;j++)if(pc(a[j])==2)return j;abort();}
 vector<pair<int,int>> es()const{vector<pair<int,int>> z;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(a[i]>>j&1)z.emplace_back(i,j);return z;}
};
string canon(const G&g,vector<U> c){
 for(;;){bool split=false;
 for(U s:c){vector<U>d;for(U t:c){if(!(t&(t-1))){d.push_back(t);continue;}
 U b[4]={};for(U k=t;k;k&=k-1)b[pc(g.a[lo(k)]&s)]|=k&-k;
 for(U x:b)if(x)d.push_back(x);}
 if(d.size()>c.size()){c.swap(d);split=true;break;}}
 if(!split)break;}
 int z=-1,best=99;for(int i=0;i<(int)c.size();i++)if(pc(c[i])>1&&pc(c[i])<best)z=i,best=pc(c[i]);
 if(z<0){string s;for(int i=0;i<g.n;i++){U r=0;for(int j=0;j<i;j++)if(g.a[lo(c[i])]&c[j])r|=1u<<j;s+=char(r);s+=char(r>>8);}return s;}
 U t=c[z],seen=0;string res;
 for(U k=t;k;k&=k-1){U b=k&-k;bool twin=false;for(U h=seen;h;h&=h-1)
 if(!((g.a[lo(b)]^g.a[lo(h)])&~(b|(h&-h)))){twin=true;break;}
 if(twin)continue;seen|=b;auto d=c;d[z]=b;d.insert(d.begin()+z+1,t^b);
 string s=canon(g,d);if(res.empty()||s<res)res=move(s);}return res;
}
vector<G> cub[17],pole[17];
void dia(G&g,int a){for(auto [x,y]:vector<pair<int,int>>{{0,1},{0,2},{1,2},{1,3},{2,3}})g.e(a+x,a+y);}
void census(){
 int expect[]={0,0,1,2,5,19,85,509,4060};
 for(int n=4;n<=16;n++){unordered_set<string> keys;
 auto put=[&](G g){U full=(1u<<n)-1;vector<U> c={full};if(n%2){U b=1u<<g.root();c={b,full^b};}
 if(keys.insert(canon(g,c)).second)(n%2?pole[n]:cub[n]).push_back(g);};
 if(n%2){if(n>11)continue;
 for(auto&h:cub[n-1])for(auto [x,y]:h.es()){G g=h;int r=g.n++;g.d(x,y);g.e(x,r);g.e(r,y);put(g);}
 for(auto g:pole[n-2]){int t=g.root(),a=g.n++,b=g.n++,x=lo(g.a[t]),y=lo(g.a[t]^(1u<<x));
 g.d(t,x);g.d(t,y);g.e(t,a);g.e(t,b);g.e(a,b);g.e(a,x);g.e(b,y);put(g);}
 for(auto g:pole[n-4]){int t=g.root(),a=g.n;g.n+=4;dia(g,a);g.e(t,a);put(g);}continue;}
 if(n==4){G g;g.n=4;for(int i=0;i<4;i++)for(int j=0;j<i;j++)g.e(i,j);put(g);}
 for(auto&h:cub[n-2]){auto es=h.es();for(int i=0;i<(int)es.size();i++)for(int j=0;j<i;j++){
 auto[a,b]=es[i];auto[c,d]=es[j];G g=h;int x=g.n++,y=g.n++;g.d(a,b);g.d(c,d);
 g.e(a,x);g.e(b,x);g.e(c,y);g.e(d,y);g.e(x,y);put(g);}}
 for(int k=5;k<=n/2;k+=2)for(auto&h:pole[k])for(auto&j:pole[n-k]){
 G g=h;g.n=n;for(auto [a,b]:j.es())g.e(k+a,k+b);g.e(h.root(),k+j.root());put(g);}
 if(n>=8&&n%4==0){G g;g.n=n;for(int i=0;i<n;i+=4){dia(g,i);g.e(i+3,(i+4)%n);}put(g);}
 if(n==14){G g;g.n=n;for(int i=2;i<n;i+=4){dia(g,i);g.e(0,i);g.e(1,i+3);}put(g);}
 assert(int(cub[n].size())==expect[n/2]);}}
using B=bitset<4913>;
struct S{int k,c,d;};
S st(int t){return t<12?S{t/6,1+t%6/3,1+t%3}:t<15?S{2,0,t-11}:S{3,t-14,0};}
int enc(int k,int c,int d){return k<2?6*k+3*(c-1)+d-1:k==2?11+d:14+c;}
struct Piece{
 G g;int p[3];U full;U ball[4][20]{},nb[3][256]{};
 Piece(const G&base,int del){int mp[20],k=0,j=0;g.n=base.n-1;
 for(int i=0;i<base.n;i++)if(i!=del){mp[i]=k++;if(base.a[del]>>i&1)p[j++]=mp[i];}
 assert(j==3);for(auto [a,b]:base.es())if(a!=del&&b!=del)g.e(mp[a],mp[b]);
 full=(1u<<g.n)-1;
 for(int h=0;h<3;h++)for(int m=1;m<256;m++){int v=h*8+lo(m);nb[h][m]=nb[h][m&(m-1)]|(v<g.n?g.a[v]:0);}
 for(int i=0;i<g.n;i++){ball[0][i]=1u<<i;for(int r=1;r<=3;r++)ball[r][i]=ball[r-1][i]|adj(ball[r-1][i]);}}
 U adj(U m)const{return nb[0][m&255]|nb[1][m>>8&255]|nb[2][m>>16];}
 bool connected(){U m=1;for(;;){U q=m|adj(m);if(q==m)return m==full;m=q;}}
 struct Pack{U m;array<int,3>d;};
 void packs(int r,U m,U can,vector<Pack>&out){
 array<int,3>d;for(int j=0;j<3;j++){int a=0;while(a<r&&!(ball[a][p[j]]&m))a++;d[j]=a;}
 out.push_back({m,d});
 while(can){U u=can&-can;can^=u;packs(r,m|u,can&~ball[r][lo(u)],out);}}
 B profiles(){
 B s;U ps=(1u<<p[0])|(1u<<p[1])|(1u<<p[2]);
 vector<Pack>cs,ds;packs(2,0,full,cs);packs(3,0,full,ds);
 for(auto&c:cs)for(auto&d:ds){if(c.m&d.m)continue;
 U low=full&~(c.m|d.m),left=low,a=0,flips[3]={};int nf=0;bool ok=true;
 while(left){U f=left&-left,u=f,v=0;bool even=true;
 while(f){U ns=adj(f)&low;if(ns&(even?u:v)){ok=false;break;}f=ns&~(u|v);even=!even;if(even)u|=f;else v|=f;}
 if(!ok)break;U comp=u|v;if(comp&ps)flips[nf++]=comp;a|=u;left&=~comp;}
 if(!ok)continue;
 for(int mask=0;mask<(1<<nf);mask++){U x=a;for(int j=0;j<nf;j++)if(mask>>j&1)x^=flips[j];
 int z=0;for(int j=0;j<3;j++){int k=c.d[j]==0?2:d.d[j]==0?3:(x>>p[j]&1?0:1);z=17*z+enc(k,c.d[j],d.d[j]);}
 s.set(z);}}return s;
 }};
struct Type{G g;int v;B sig;array<B,6> lang;};
vector<Type> ts;B comp[4913],shortcut[8];int pm[6][4913],ord[6][3];
const int Q=48*48*48;using K=bitset<Q>;K masks[3][4];using H=bitset<2460>;H hits[Q];int wt[3]={2304,48,1};
int code(int x,int y,int z){return 2304*x+48*y+z;}
int contract(S x){return 12*(x.k<2?(1<<x.k):0)+4*x.c+x.d;}
extern "C" int prepare(const char *file){
 census();int p[]={0,1,2},k=0;
 do{copy(p,p+3,ord[k]);for(int i=0;i<4913;i++){int t[]={i/289,i/17%17,i%17};
 pm[k][i]=289*t[p[0]]+17*t[p[1]]+t[p[2]];}k++;}while(next_permutation(p,p+3));
 for(int i=0;i<Q;i++)for(int j=0;j<3;j++){int t=i/wt[j]%48;
 masks[j][0][i]=t/4%3>0;masks[j][1][i]=t%4>0;masks[j][2][i]=!(t/12&1);masks[j][3][i]=!(t/12&2);}
 for(int i=0;i<4913;i++){S x[]={st(i/289),st(i/17%17),st(i%17)};
 for(int a=0;a<8;a++){bool ok=true;for(int j=0;j<3;j++)if((a>>j&1)&&!x[(j+1)%3].d&&!x[(j+2)%3].d)ok=false;
 if(ok)shortcut[a].set(i);}
 for(int j=0;j<4913;j++){bool ok=true;int l=0;
 for(int w:{289,17,1}){auto y=st(j/w%17),u=x[l++];if((u.k<2&&u.k==y.k)||u.c+y.c<2||u.d+y.d<3){ok=false;break;}}
 if(ok)comp[i].set(j);}}
 vector<G>gs;for(int n=4;n<=16;n+=2)for(auto&g:cub[n])gs.push_back(g);
 G a,b;a.n=14;a.a={28,76,515,1027,4129,2128,8226,3584,14336,1156,648,416,8464,4416};gs.push_back(a);
 b.n=18;b.a={50,131077,74,16404,65545,8257,32804,26624,45056,99328,133632,132224,82176,416,4232,832,4624,3074};gs.push_back(b);
 int total=0;for(auto&g:gs)for(int v=0;v<g.n;v++){
 Piece h(g,v);if(!h.connected())continue;total++;
 B s=h.profiles(),l;int a=0;for(int j=0;j<3;j++)if(h.g.a[h.p[(j+1)%3]]>>h.p[(j+2)%3]&1)a|=1<<j;
 for(int i=s._Find_first();i<4913;i=s._Find_next(i))l|=comp[i];l&=shortcut[a];
 bool done=false;for(auto&t:ts){for(auto&f:t.lang)if((f&~l).none()){done=true;break;}if(done)break;}if(done)continue;
 Type t{g,v,s,{}};for(int i=l._Find_first();i<4913;i=l._Find_next(i))for(int j=0;j<6;j++)t.lang[j].set(pm[j][i]);
 ts.erase(remove_if(ts.begin(),ts.end(),[&](const Type&u){for(auto&f:t.lang)if((f&~u.lang[0]).none())return true;return false;}),ts.end());
 ts.push_back(move(t));}
 assert(total==72924&&ts.size()==410);ofstream out(file);
 for(int h=0;h<(int)ts.size();h++){auto&t=ts[h];B closure=t.sig,mx=t.sig;K r;
 for(int i=4912;i>=0;i--)if(closure[i])for(int w:{1,17,289}){
 int y=i/w%17;auto x=st(y);
 for(int z:{x.c>1?enc(x.k,x.c-1,x.d):-1,x.d>1?enc(x.k,x.c,x.d-1):-1})if(z>=0){int j=i+w*(z-y);closure.set(j);mx.reset(j);}}
 for(int i=mx._Find_first();i<4913;i=mx._Find_next(i))r.set(code(contract(st(i/289)),contract(st(i/17%17)),contract(st(i%17))));
 for(int j=0;j<3;j++){int w=wt[j];
 for(int i=0;i<2;i++)r|=(r&masks[j][0])>>(4*w);
 for(int i=0;i<3;i++)r|=(r&masks[j][1])>>w;
 r|=(r&masks[j][2])<<(12*w);r|=(r&masks[j][3])<<(24*w);}
 for(int q=r._Find_first();q<Q;q=r._Find_next(q)){
 int z[]={q/2304,q/48%48,q%48};for(int k=0;k<6;k++){auto&p=ord[k];hits[code(z[p[0]],z[p[1]],z[p[2]])].set(6*h+k);}}
 for(int k=0;k<6;k++){out<<t.g.n<<" "<<t.v<<" "<<k;for(int j=0;j<t.g.n;j++)out<<" "<<t.g.a[j];
 for(int i=mx._Find_first();i<4913;i=mx._Find_next(i))out<<" "<<pm[k][i];out<<"\n";}
 }
 return total;
}
// Maintained remainder is a disjoint union of Cartesian products. Every
// subtraction is exact; heuristic choices only affect running time.
using Row=array<int,10>;vector<Row> rem;vector<H> masksByID;
unordered_map<H,int> table;int nc,needed[30],sampleID[10];vector<array<int,3>> links;
int intern(const H&h){auto it=table.find(h);if(it!=table.end())return it->second;int i=masksByID.size();masksByID.push_back(h);table.emplace(h,i);return i;}
extern "C" void beginCase(int k,int n,const int*ll){
 nc=k;table.clear();masksByID.clear();intern(H());H f;f.set();intern(f);Row r{};fill_n(r.begin(),k,1);
 rem={r};links.clear();for(int i=0;i<n;i++,ll+=3)links.push_back({ll[0],ll[1],ll[2]});
}
extern "C" int query(int*out){if(rem.empty())return 0;
 for(int i=0;i<nc;i++)out[i]=sampleID[i]=masksByID[rem.back()[i]]._Find_first();return rem.size();}
int joinrule(int q,int r){return 12*((q/12)&(r/12))+4*max(q/4%3,r/4%3)+max(q%4,r%4);}
void mergeRows(vector<Row>&v,bool repeat){
 for(int i=0;i<nc;i++){map<Row,int> m;
 for(Row r:v){int h=r[i];r[i]=0;auto [it,fresh]=m.emplace(r,h);if(!fresh&&it->second!=h){H un=masksByID[it->second]|masksByID[h];it->second=intern(un);}}
 v.clear();for(auto&[r,a]:m){Row x=r;x[i]=a;v.push_back(x);}}
 if(repeat&&v.size()>1000)mergeRows(v,false);
}
void subtractBox(const Row&b){
 vector<Row> next;for(auto&r:rem){Row inter{};bool dis=false;
 for(int j=0;j<nc;j++){if(r[j]==b[j]||b[j]==1){inter[j]=r[j];continue;}
 H x=masksByID[r[j]]&masksByID[b[j]];if(x.none()){dis=true;break;}inter[j]=intern(x);}
 if(dis){next.push_back(r);continue;}
 Row z=r;
 for(int j=0;j<nc;j++)if(r[j]!=inter[j]){H diff=masksByID[r[j]]^masksByID[inter[j]];z[j]=intern(diff);
 next.push_back(z);z[j]=inter[j];}}
 rem.swap(next);
}
struct Opt{int a,b;};
vector<Opt> opts[4];int nodes,lim;set<Row> boxes;
void collect(const Row&q){
 Row r{};for(int j=0;j<nc;j++){if(hits[q[j]].none())return;r[j]=intern(hits[q[j]]);}boxes.insert(r);
}
void enumerateBoxes(int h,Row&r,bool target){
 if(++nodes>lim)return;
 if(h==(int)links.size()){collect(r);return;}
 auto [p,q,d]=links[h];int i=p/3,j=q/3,w=wt[p%3],z=wt[q%3],a=r[i],b=r[j],t=a/w%48,u=b/z%48;
 struct Candidate{int x,y;size_t weight;};vector<Candidate> c;
 for(auto o:opts[d]){int x=a+w*(joinrule(t,o.a)-t),y=b+z*(joinrule(u,o.b)-u);
 if(target&&(!hits[x][sampleID[i]]||!hits[y][sampleID[j]]))continue;
 size_t weight=hits[x].count()*hits[y].count();if(!weight)continue;
 if(none_of(c.begin(),c.end(),[&](auto e){return e.x==x&&e.y==y;}))c.push_back({x,y,weight});}
 sort(c.begin(),c.end(),[](auto u,auto v){return u.weight>v.weight;});
 for(auto e:c){r[i]=e.x;r[j]=e.y;enumerateBoxes(h+1,r,target);if(nodes>lim)break;}
 r[i]=a;r[j]=b;
}
extern "C" int mark(const int*req,const int*sig){
 if(opts[1].empty())for(int d=1;d<=3;d++)for(int m=d==1?0:3;m<=3;m++)
 for(int c=0;c<=max(0,3-d);c++)for(int h=0;h<=4-d;h++)
 opts[d].push_back({12*m+4*c+h,12*(d==1?(3^m):3)+4*(max(0,3-d)-c)+4-d-h});
 boxes.clear();Row original{},exact{};
 for(int i=0;i<nc;i++){original[i]=code(req[3*i],req[3*i+1],req[3*i+2]);
 int t[3];for(int j=0;j<3;j++){auto s=st(sig[i]/(j==0?289:j==1?17:1)%17);t[j]=contract(s);
 assert(joinrule(t[j],req[3*i+j])==t[j]);}exact[i]=code(t[0],t[1],t[2]);assert(hits[exact[i]][sampleID[i]]);}
 for(auto [p,q,d]:links){int a=exact[p/3]/wt[p%3]%48,b=exact[q/3]/wt[q%3]%48;
 assert((d!=1||!(a/12&b/12))&&a/4%3+b/4%3+d>2&&a%4+b%4+d>3);}
 // Widen the actual witness in several orders. These boxes guarantee progress
 // even when an enumeration budget is exhausted.
 for(int pass=0;pass<2*nc;pass++){Row r=exact;
 for(int z=0;z<nc;z++){int i=(pass/2+(pass%2?nc-z:z))%nc,entry[3];copy(req+3*i,req+3*i+3,entry);
 for(auto [p,q,d]:links){if(q/3==i)swap(p,q);if(p/3!=i)continue;
 int v=r[q/3]/wt[q%3]%48,idx=p%3;
 entry[idx]=joinrule(entry[idx],12*(d==1?(3^v/12):3)+4*max(0,3-d-v/4%3)+max(0,4-d-v%4));}
 r[i]=code(entry[0],entry[1],entry[2]);assert(hits[r[i]][sampleID[i]]);}
 collect(r);}
 for(int mode=0;mode<2;mode++){nodes=0;lim=nc<=3?3200:500;Row r=original;enumerateBoxes(0,r,mode==0);}
 vector<Row> learned(boxes.begin(),boxes.end());mergeRows(learned,false);
 auto volume=[](const Row&r){long double v=1;for(int j=0;j<nc;j++)v*=masksByID[r[j]].count();return v;};
 vector<pair<long double,Row>> sorted;for(auto&r:learned)sorted.emplace_back(volume(r),r);
 sort(sorted.rbegin(),sorted.rend());
 bool cut=false;int used=0;for(auto&[v,r]:sorted){bool target=true;for(int j=0;j<nc;j++)target&=masksByID[r[j]][sampleID[j]];
 if(used>=(nc<=3?100:24)&&(!target||cut))continue;
 subtractBox(r);used++;cut|=target;if(rem.empty())break;}
 if(!rem.empty())assert(cut);if(rem.size()>32)mergeRows(rem,false);
 return rem.size();
}
}
'''
P=nx.petersen_graph()
N=[sorted(P[i]) for i in P]
R=(1,1,2,3)
auto=list(nx.algorithms.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
I=C.c_int
def arr(xs):
    xs=list(xs);return (I*len(xs))(*xs)
def state(t):
    if t<12:return t//6,1+t%6//3,1+t%3
    return (2,0,t-11) if t<15 else (3,t-14,0)
def graph(S,T,layout=None):
    g=nx.Graph();ends={};per=list(permutations(range(3)))
    for x in P:
        if x in S and layout is not None:
            r=desc[layout[S.index(x)]];n,v,k=r[:3];adj=r[3:3+n]
            ps=[j for j in range(n) if adj[v]>>j&1]
            ends[x]=[(x,ps[j]) for j in per[k]]
            for j in range(n):
                if j==v:continue
                g.add_node((x,j))
                g.add_edges_from(((x,i),(x,j)) for i in range(j) if i!=v and adj[j]>>i&1)
        elif x in S or x in T:
            ends[x]=[(x,j) for j in range(3)];g.add_edges_from(combinations(ends[x],2))
        else:g.add_node((x,0));ends[x]=[(x,0)]*3
    for x,y in P.edges:g.add_edge(ends[x][N[x].index(y)],ends[y][N[y].index(x)])
    return g
def fullcheck(S,T,layout):
    g=nx.convert_node_labels_to_integers(graph(S,T,layout),ordering="sorted")
    assert nx.is_connected(g) and all(d==3 for _,d in g.degree())
    f=[]
    for i in g:
        a=[4*i+c+1 for c in range(4)];f.append(a);f.extend([-u,-v] for u,v in combinations(a,2))
    for i,ds in nx.all_pairs_shortest_path_length(g,cutoff=3):
        for j,d in ds.items():
            if j>i:f.extend([-4*i-c-1,-4*j-c-1] for c,r in enumerate(R) if d<=r)
    with Solver(name="m22",bootstrap_with=f) as s:ok=s.solve()
    print("full graph SAT",ok,"graph6",nx.to_graph6_bytes(g,header=False).strip(),flush=True)
    if not ok:
        print("candidate edges",sorted(g.edges()),flush=True)
        with Solver(name="g4",bootstrap_with=f) as s:assert not s.solve()
        raise SystemExit
def run(S,T,deadline):
    k=len(S);g=graph(S,T)
    ps=[(x,j) for x in S for j in range(3)]
    V=sorted(set(g)-set(ps));ds=dict(nx.all_pairs_shortest_path_length(g))
    links=[]
    for i,j in combinations(range(k),2):
        a,b=S[i],S[j]
        omit=[e for x in (a,b) for e in combinations([(x,z) for z in range(3)],2)]
        g.remove_edges_from(omit)
        for u in range(3):
            d=nx.single_source_shortest_path_length(g,(a,u),cutoff=3)
            for v in range(3):
                if (b,v) in d:links.append((3*i+u,3*j+v,d[b,v]))
        g.add_edges_from(omit)
    links.sort(key=lambda t:-t[2]);lib.beginCase(k,len(links),arr(a for row in links for a in row))
    ids=IDPool();f=[]
    vx=[[ids.id(("x",i,c)) for c in range(4)] for i in range(len(V))]
    pt=[[ids.id(("t",i,t)) for t in range(17)] for i in range(3*k)]
    for i,x in enumerate(V):
        f.append(vx[i]);f.extend([-u,-v] for u,v in combinations(vx[i],2))
        for j,y in enumerate(V[:i]):
            f.extend([-vx[i][c],-vx[j][c]] for c,r in enumerate(R) if ds[x][y]<=r)
        for j,p in enumerate(ps):
            d=ds[p][x]
            for t in range(17):
                s,a,b=state(t);q=pt[j][t]
                if s<2 and d==1:f.append([-q,-vx[i][s]])
                if d+a<=2:f.append([-q,-vx[i][2]])
                if d+b<=3:f.append([-q,-vx[i][3]])
    for i,j,d in links:
        for t in range(17):
            s,a,b=state(t)
            for u in range(17):
                z,c,h=state(u)
                if (d==1 and s==z and s<2) or a+c+d<=2 or b+h+d<=3:f.append([-pt[i][t],-pt[j][u]])
    with Solver(name="g4",bootstrap_with=f) as solver:
        added=set();gates={};steps=0;layout=(I*k)()
        while (cells:=lib.query(layout)):
            if time.monotonic()>deadline or cells>20000:return "partial",steps
            gatevars=[]
            for j,h in enumerate(layout):
                if (j,h) not in gates:
                    gate=ids.id(("gate",j,h));gates[j,h]=gate;cl=[-gate]
                    for z in profs[h]:
                        q=ids.id(("prof",j,z));cl.append(q)
                        if (j,z) in added:continue
                        added.add((j,z))
                        for l,w in enumerate((289,17,1)):solver.add_clause([-q,pt[3*j+l][z//w%17]])
                    solver.add_clause(cl)
                gatevars.append(gates[j,h])
            if not solver.solve(assumptions=gatevars):
                print("conservative hole",S,T,list(layout),flush=True);fullcheck(S,T,layout);return "restricted",steps
            pos=set(solver.get_model());col=[next(c for c in range(4) if vx[i][c] in pos) for i in range(len(V))]
            sig=[next(z for z in profs[h] if ids.id(("prof",j,z)) in pos) for j,h in enumerate(layout)]
            req=[]
            for p in ps:
                m,a,b=3,0,0
                for x,c in zip(V,col):
                    d=ds[p][x]
                    if c<2 and d==1:m&=~(1<<c)
                    if c==2:a=max(a,3-d)
                    if c==3:b=max(b,4-d)
                req.append(12*m+4*a+b)
            lib.mark(arr(req),arr(sig));steps+=1
    return "all",steps

start=time.monotonic()
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d).resolve();(p/"go.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","-shared","-fPIC","go.cpp","-o","go.so"],cwd=p,check=True)
    lib=C.CDLL(str(p/"go.so"));file=p/"mins"
    assert lib.prepare(str(file).encode())==72924
    desc=[list(map(int,l.split())) for l in file.read_text().splitlines()]
    assert len(desc)==2460;profs=[r[3+r[0]:] for r in desc]
    print("prepared",len(profs),"oriented prototypes; seconds",round(time.monotonic()-start,1),flush=True)
    # First close the two missing four-site orbits, then lift three arbitrary
    # sites over all templates. Give the largest unresolved layouts the rest.
    for S in ((0,1,2,6),(0,1,3,8)):
        print("four-site",S,run(S,(),min(start+85,time.monotonic()+26)),flush=True)
    for S in ((0,1,2),(0,1,3),(0,2,6),(0,2,8)):
        out=sorted(set(P)-set(S));stab=[h for h in auto if {h[x] for x in S}==set(S)]
        seen=set();hist=Counter();calls=0;largest=0
        for k in range(8):
            for T in combinations(out,k):
                if T in seen:continue
                orb={tuple(sorted(h[x] for x in T)) for h in stab};seen.update(orb)
                if time.monotonic()>start+270:
                    print("frontier",S,T,"certified masks",hist["all"],flush=True);raise SystemExit
                status,nw=run(S,T,min(start+273,time.monotonic()+7))
                hist[status]+=len(orb);calls+=nw;largest=max(largest,nw)
        print("three holes",S,"of 128 triangle masks",dict(hist),"exterior witnesses",calls,
              "max per orbit",largest,"seconds",round(time.monotonic()-start,1),flush=True)
    seen=set()
    for k in range(5,11):
        for S in combinations(range(10),k):
            if S in seen:continue
            seen.update(tuple(sorted(h[x] for x in S)) for h in auto)
            if S==(0,1,2,8,9):continue
            if time.monotonic()>start+270:print("frontier",S,flush=True);raise SystemExit
            print("larger orbit",S,run(S,(),min(start+274,time.monotonic()+9)),flush=True)
```
