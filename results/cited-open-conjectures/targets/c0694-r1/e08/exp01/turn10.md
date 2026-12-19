```python
from pathlib import Path
from tempfile import TemporaryDirectory
import itertools, subprocess, random
import networkx as nx

src = r'''
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <numeric>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;
using P=uint64_t;
const P I=0xfedcba9876543210ULL;
int im(P x,int i){return (x>>(4*i))&15;}
P sw(P x,int i,int j){P a=im(x,i)^im(x,j);return x^(a<<(4*i))^(a<<(4*j));}
P mul(P x,P y){P z=0;for(int i=0;i<16;i++)z|=P(im(y,im(x,i)))<<(4*i);return z;}
P iv(P x){P z=0;for(int i=0;i<16;i++)z|=P(i)<<(4*im(x,i));return z;}
P cy(vector<int>a){P z=I;for(unsigned i=0;i<a.size();i++)z^=P(a[i]^a[(i+1)%a.size()])<<(4*a[i]);return z;}
int ty(P x){int vis=0,k=0;for(int i=0;i<16;i++)if(!(vis>>i&1)){int j=i,l=0;
do{vis|=1<<j;j=im(x,j);l++;}while(j!=i);if(l>5)return -1;if(l>1)k+=1<<(3*(l-2));}return k;}
enum{F5=512,F42=65,F33=16,F322=10,F2222=4};
vector<pair<int,int>> E;int em[120],eid[16][16];
struct Tr{P x;int mask;};vector<Tr>A;map<P,int> aid;
pair<int,int> ends(P x){int v[2],n=0;for(int i=0;i<16;i++){
 int j=im(x,i),k=im(x,j);if(j>i&&k>i&&im(x,k)==i){assert(n<2);v[n++]=aid.at(cy({i,j,k}));}}
 assert(n==2);return {v[0],v[1]};}
int outer(P z){for(int i=0;i<16;i++){int j=im(z,i);if(j>i&&im(z,j)==i)return eid[i][j];}return -1;}
struct Hits{
 static const int N=1<<22;vector<P>K=vector<P>(N),V=vector<P>(N);int size=0;
 int home(P z){z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;z^=z>>27;return (z*0x94d049bb133111ebULL)>>42;}
 int pos(P x){int i=home(x);while(K[i]&&K[i]!=x)i=(i+1)&(N-1);return i;}
 P get(P x){return V[pos(x)];}
 void put(P x,P y){int i=pos(x);assert(!K[i]);K[i]=x;V[i]=y;size++;}
 void erase(P x){int i=pos(x);assert(K[i]);int j=i;
 for(;;){j=(j+1)&(N-1);if(!K[j])break;int h=home(K[j]);if(((i-h)&(N-1))<((j-h)&(N-1))){K[i]=K[j];V[i]=V[j];i=j;}}
 K[i]=V[i]=0;size--;}
};
struct Row{P x;int r,m;};
struct DS{int p[2240];DS(){iota(p,p+2240,0);}int get(int x){return p[x]==x?x:p[x]=get(p[x]);}void join(int a,int b){p[get(a)]=get(b);}};
struct Run{
 int b;mt19937 g;P q,qi;set<P>C,F;Hits H;vector<Row>rows;
 Run(int b,P p):b(b),g(17000+b),q(p),qi(iv(p)){}
 P act(P x,int r){return r?mul(x,q):x;}P rel(P x,int r){return r?mul(x,qi):x;}
 P join(int a,int d,int r){return act(A[a].x^A[d].x^I,r);}
 bool legal(P x,P ignore=0){for(auto [i,j]:E){P y=H.get(sw(x,i,j));if(y&&y!=ignore)return false;}return true;}
 void add(P x){assert(C.insert(x).second);for(auto [i,j]:E)H.put(sw(x,i,j),x);}
 void del(P x){assert(C.erase(x));for(auto [i,j]:E)H.erase(sw(x,i,j));}
 int count33(int r){int n=0;for(P x:C)n+=ty(rel(x,r))==F33;return n;}
 void five(){add(I);add(q);int n[2]={ty(q)==F5,ty(qi)==F5};
 vector<int>v(16);iota(v.begin(),v.end(),0);
 for(int k=0;n[0]<910||n[1]<910;k++){assert(k<300000);
 int r=n[0]==910?1:n[1]==910?0:k%2;shuffle(v.begin(),v.end(),g);
 P x=act(cy({v[0],v[1],v[2],v[3],v[4]}),r);int t=ty(rel(x,1-r))==F5;
 if(n[1-r]+t>910||!legal(x))continue;add(x);n[r]++;n[1-r]+=t;}}
 vector<int> demand(){
 vector<int> d(2240,1);
 for(int r:{0,1})for(P x:C){P z=rel(x,r);int t=ty(z);
 if(t==F33){auto [a,b]=ends(z);d[r*1120+a]^=1;d[r*1120+b]^=1;}
 if(t==F5)for(auto [i,j]:E){P s=sw(z,i,j);if(ty(s)!=9)continue;
 int e=outer(s);auto [u,v]=E[e];d[r*1120+aid.at(sw(s,u,v))]^=1;}}
 return d;}
 using Graph=vector<vector<int>>;
 Graph priv(int r,DS *ds=nullptr,vector<P>*shared=nullptr){
 Graph G(1120);for(int a=0;a<1120;a++)for(int b=0;b<a;b++)if(!(A[a].mask&A[b].mask)){
 P x=join(a,b,r);int t=ty(rel(x,1-r));if(t==F5||!legal(x))continue;
 if(t==F33){if(shared)shared->push_back(x);continue;}
 G[a].push_back(b);G[b].push_back(a);if(ds)ds->join(1120*r+a,1120*r+b);}
 for(auto &v:G)shuffle(v.begin(),v.end(),g);return G;}
 bool parity(){
 auto od=demand();DS ds;vector<P>sh;Graph G[]={priv(0,&ds,&sh),priv(1,&ds)};
 using Bits=bitset<2240>;Bits rhs;
 for(int i=0;i<2240;i++)if(od[i])rhs.flip(ds.get(i));
 map<int,pair<Bits,Bits>> basis;vector<P> source;Bits witness;
 auto reduce=[&](Bits& v,Bits& w){for(auto it=basis.rbegin();it!=basis.rend();it++)if(v[it->first]){v^=it->second.first;w^=it->second.second;}};
 for(P x:sh){if(rhs.none())break;Bits v,w;
 for(int r:{0,1}){auto [a,b]=ends(rel(x,r));v.flip(ds.get(1120*r+a));v.flip(ds.get(1120*r+b));}
 reduce(v,w);if(v.none())continue;int i=2239;while(!v[i])i--;w.set(source.size());source.push_back(x);basis[i]={v,w};
 reduce(rhs,witness);}
 printf("private components with residual odd charge %zu; shared parity switches needed %zu\n",rhs.count(),witness.count());
 if(rhs.any())return false;
 for(int i=0;i<(int)source.size();i++)if(witness[i]){if(!legal(source[i]))return false;add(source[i]);}
 od=demand();
 for(int r:{0,1}){
 vector<int>order(1120);iota(order.begin(),order.end(),0);
 stable_sort(order.begin(),order.end(),[&](int a,int b){return G[r][a].size()<G[r][b].size();});
 for(int a:order)if(od[1120*r+a]){
 bool done=false;
 for(int attempt=0;attempt<6&&!done;attempt++){
 vector<int> par(1120,-1),que{a};par[a]=a;int end=-1;
 for(unsigned i=0;i<que.size()&&end<0;i++){
 int u=que[i];auto &ne=G[r][u];if(attempt)shuffle(ne.begin(),ne.end(),g);
 for(int v:ne){if(par[v]>=0||!legal(join(u,v,r)))continue;par[v]=u;
 if(od[1120*r+v]){end=v;break;}que.push_back(v);}
 }
 if(end<0)break;
 vector<P> path;for(int v=end;v!=a;v=par[v]){P x=join(v,par[v],r);if(!legal(x))break;add(x);path.push_back(x);
 if(par[v]==a)done=true;}
 if(!done){for(P x:path)del(x);}else{od[1120*r+a]^=1;od[1120*r+end]^=1;}
 }
 if(!done){printf("unroutable layer %d %d\n",r,a);return false;}
 }}
 auto t=demand();assert(count(t.begin(),t.end(),1)==0);return true;}
 bool pad(int r,int target){
 int n=count33(r);
 for(int epoch=0;epoch<30&&n<target;epoch++){
 Graph G=priv(r);vector<vector<char>> adj(1120,vector<char>(1120));
 for(int a=0;a<1120;a++)for(int b:G[a])adj[a][b]=1;
 int start=n;
 for(int it=0;it<30000&&n<target&&n-start<280;it++){
 int diff=target-n;int k=(diff%4==0)?4:3;
 if(diff<k||diff-k==1||diff-k==2||diff-k==5){if(diff>=4&&diff-4!=1&&diff-4!=2&&diff-4!=5)k=4;else if(diff!=3&&diff!=6)break;}
 int a=g()%1120;if(G[a].size()<2)continue;
 int u=G[a][g()%G[a].size()],v=G[a][g()%G[a].size()];if(u==v)continue;
 vector<int> path{a,u};if(k==3){if(!adj[u][v])continue;}else{
 int w=-1,t=g()%G[u].size();for(unsigned j=0;j<G[u].size();j++){
 int z=G[u][(t+j)%G[u].size()];if(z!=a&&adj[v][z]){w=z;break;}}
 if(w<0)continue;path.push_back(w);}
 path.push_back(v);path.push_back(a);vector<P>tmp;
 for(int j=0;j<k;j++){P x=join(path[j],path[j+1],r);if(!legal(x))break;add(x);tmp.push_back(x);}
 if((int)tmp.size()==k)n+=k;else for(P x:tmp)del(x);}
 if(n==start)break;}
 printf("root %d degree-parity preserving padding %d/%d\n",r,n,target);return n==target;}
 bool four(){
 F=C;for(int r:{0,1})for(int a=0;a<16;a++)for(int b=a+1;b<16;b++)
 for(int c=b+1;c<16;c++)for(int d=c+1;d<16;d++){vector<int>u={b,c,d};
 do{rows.push_back({act(cy({a,u[0],u[1],u[2]}),r),r,(1<<a)|(1<<b)|(1<<c)|(1<<d)});}while(next_permutation(u.begin(),u.end()));}
 vector<int>ord(120);iota(ord.begin(),ord.end(),0);
 for(int pass=0;pass<70;pass++){
 shuffle(rows.begin(),rows.end(),g);int miss=0,stuck=0;
 for(auto s:rows){if(H.get(s.x))continue;miss++;shuffle(ord.begin(),ord.end(),g);
 P best=0;vector<P> bb;int cost=4;
 for(int k:ord){if(em[k]&s.m)continue;auto [i,j]=E[k];P x=sw(s.x,i,j);int t=ty(rel(x,1-s.r));if(t==F5||t==F33)continue;
 vector<P> bad;bool ok=1;
 for(auto [u,v]:E){P y=H.get(sw(x,u,v));if(!y)continue;if(F.count(y)){ok=0;break;}
 if(find(bad.begin(),bad.end(),y)==bad.end())bad.push_back(y);if((int)bad.size()>=cost){ok=0;break;}}
 if(ok){bb=bad;best=x;cost=bad.size();if(!cost)break;}}
 if(best){for(P y:bb)del(y);add(best);}else stuck++;}
 if(pass<3||!miss||stuck==miss)printf("four pass %d missing %d frozen-blocked %d\n",pass,miss,stuck);
 if(!miss)return true;if(stuck==miss)return false;}return false;}
 vector<int> loads(int r){vector<int>h(120);for(P x:C){P z=rel(x,r);int t=ty(z);
 if(t==F42)h[outer(z)]++;if(t==F5)for(int i=0;i<16;i++)if(im(z,i)!=i)h[eid[i][im(z,i)]]++;}return h;}
 bool tune(int r){auto h=loads(r);vector<int>ord(120);iota(ord.begin(),ord.end(),0);
 for(int pass=0;pass<45;pass++){
 vector<P>v(C.begin(),C.end());shuffle(v.begin(),v.end(),g);
 for(P x:v){if(F.count(x)||!C.count(x))continue;P z=rel(x,r);if(ty(z)!=F42)continue;
 int t=ty(rel(x,1-r));if(t==F5||t==F42||t==F33)continue;int e=outer(z);if(h[e]%3==1)continue;
 auto [i,j]=E[e];P s=sw(x,i,j),sr=sw(z,i,j);shuffle(ord.begin(),ord.end(),g);
 for(int f:ord){if(e==f||h[f]%3==1)continue;auto [a,b]=E[f];if(im(sr,a)!=a||im(sr,b)!=b)continue;
 P y=sw(s,a,b);int t=ty(rel(y,1-r));if(t==F5||t==F42||t==F33||!legal(y,x))continue;
 del(x);add(y);h[e]--;h[f]++;break;}}
 if(all_of(h.begin(),h.end(),[](int h){return h%3==1;}))return true;}return false;}
 void graphs(int r){
 FILE*out=fopen(("g"+to_string(b)+to_string(r)).c_str(),"wb");assert(out);
 auto W=[&](int x){uint16_t w=x;fwrite(&w,2,1,out);};
 int h1[120]={},h2[14400]={},faces=0,rem=0,odd=0;
 for(P x:C){P z=rel(x,r);int t=ty(z);if(t!=F42&&t!=F322)continue;
 for(auto [i,j]:E){P s=sw(z,i,j);if(ty(s)!=3)continue;
 vector<int>M;for(int k=0;k<16;k++)if(im(s,k)>k&&im(s,im(s,k))==k)M.push_back(eid[k][im(s,k)]);
 sort(M.begin(),M.end());assert(M.size()==3);faces++;for(int e:M)h1[e]++;
 for(int f:M)for(int e:M)if(e<f)h2[120*e+f]^=1;}}
 for(auto a:A){
 vector<int>v,L;for(int e=0;e<120;e++)if(!(em[e]&a.mask)){auto [i,j]=E[e];if(!H.get(act(sw(a.x,i,j),r)))v.push_back(e);}
 rem+=v.size();odd+=v.size()%2;
 for(int d=0;d<120;d++)if((em[d]&a.mask)==em[d]){h1[d]+=v.size()/2;
 for(int e:v)h2[120*min(d,e)+max(d,e)]^=1;}
 for(int e:v)for(int f:v)if(e<f&&!(em[e]&em[f])){
 auto [i,j]=E[e];auto [k,l]=E[f];P x=act(sw(sw(a.x,i,j),k,l),r);int t=ty(rel(x,1-r));
 if(t==F33||t==F322||t==F2222||t==F42||t==F5||!legal(x))continue;
 L.push_back(120*e+f);}
 W(v.size());for(int e:v)W(e);W(L.size());for(int ef:L)W(ef);}
 int nonzero=count(h2,h2+14400,1);W(nonzero);for(int i=0;i<14400;i++)if(h2[i])W(i);
 fclose(out);int bad=count_if(h1,h1+120,[](int z){return (3003-z)%3!=0;});
 printf("root %d remaining %d odd layers %d; j0 residual %d (mod4 %d), j1 bad %d, j2 odd target entries %d\n",
 r,rem,odd,120120-faces-3*(rem/2),(120120-faces-3*(rem/2))%4,bad,nonzero);
 assert(!odd&&!bad);}
 void run(){five();if(!parity()){puts("five-cycle seed parity repair incomplete");return;}
 for(int r:{0,1})pad(r,1155);
 if(!four()){puts("frozen-seed four-cover incomplete");return;}
 if(!tune(0)||!tune(1)){puts("outer-edge tuning incomplete");return;}
 for(int r:{0,1})pad(r,2667);
 for(auto s:rows)assert(H.get(s.x));assert(H.size==120*(int)C.size());
 printf("verified common seed %zu centers %d distinct products\n",C.size(),H.size);
 for(int r:{0,1})graphs(r);}
};
int main(){setbuf(stdout,nullptr);for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){
 int k=E.size();em[k]=(1<<i)|(1<<j);eid[i][j]=eid[j][i]=k;E.emplace_back(i,j);}
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)for(int k=j+1;k<16;k++)for(int rev:{0,1}){
 P x=rev?cy({i,k,j}):cy({i,j,k});aid[x]=A.size();A.push_back({x,(1<<i)|(1<<j)|(1<<k)});}
 for(int b:{0,1}){printf("BRANCH %d\n",b);Run s(b,b?sw(cy({0,1,2,3}),4,5):cy({0,1,2,3,4}));s.run();}}
'''
edges=list(itertools.combinations(range(16),2))
codes=[120*i+j for i,j in itertools.combinations(range(120),2) if set(edges[i]).isdisjoint(edges[j])]
index={code:i for i,code in enumerate(codes)}
def matchcuts(path):
    w=iter(memoryview(path.read_bytes()).cast('H'))
    def chunk(): return [next(w) for _ in range(next(w))]
    layers=[(chunk(),chunk()) for _ in range(1120)]
    target=sum(1<<index[c] for c in chunk())
    assert next(w,None) is None
    rng=random.Random(170)
    def ix(a,b): return index[min(a,b)*120+max(a,b)]
    matches=[]; defects=unmatched=nalt=0
    for v,L in layers:
        G=nx.Graph()
        G.add_nodes_from(v)
        rng.shuffle(L)
        G.add_edges_from(divmod(code,120) for code in L)
        M=sorted(tuple(sorted(e)) for e in nx.max_weight_matching(G,maxcardinality=True))
        defects+=2*len(M)!=len(v)
        unmatched+=len(v)-2*len(M)
        alt=[]
        for i,j in itertools.combinations(range(len(M)),2):
            a,b=M[i]; c,d=M[j]
            for u,vv in [(c,d),(d,c)]:
                if G.has_edge(a,u) and G.has_edge(b,vv):
                    col=sum(1<<ix(*e) for e in (M[i],M[j],(a,u),(b,vv)))
                    alt.append((i,j,col))
        matches.append((M,alt))
        nalt+=len(alt)
    print(path.name,"private-pair graphs: imperfect layers",defects,"unmatched",unmatched,
          "legal alternating quadrilaterals",nalt,flush=True)
    rhs=target
    for M,alt in matches:
        for a,b in M: rhs^=1<<ix(a,b)
    basis={}
    support=0
    def reduce(x):
        while x and (k:=x.bit_length()) in basis: x^=basis[k]
        return x
    for M,alt in matches:
        rng.shuffle(alt)
        alt.sort(key=lambda t:(t[2]&~support).bit_count(),reverse=True)
        used=set()
        for i,j,z in alt:
            if i in used or j in used: continue
            t=reduce(z)
            if not t: continue
            basis[t.bit_length()]=t
            support|=z;used.update((i,j))
    print("disjoint-switch rank",len(basis),"j2 base defects",rhs.bit_count(),
          "target reached by disjoint switches",reduce(rhs)==0,flush=True)
    for M,alt in matches:
        for _,_,col in alt:
            t=reduce(col)
            if t: basis[t.bit_length()]=t
        if len(basis)==5340: break
    print("overlapping-switch rank",len(basis),"j2 affine-span test",reduce(rhs)==0,flush=True)

with TemporaryDirectory() as tmp:
    p=Path(tmp)/"s.cpp"; p.write_text(src)
    subprocess.run(["g++","-O3","-std=c++17",str(p),"-o",str(p.with_suffix(""))],check=True)
    subprocess.run([str(p.with_suffix(""))],cwd=tmp,timeout=195,check=True)
    for f in sorted(Path(tmp).glob("g??")): matchcuts(f)
```
