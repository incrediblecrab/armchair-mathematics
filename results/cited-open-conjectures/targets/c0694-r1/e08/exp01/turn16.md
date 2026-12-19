```python
from pathlib import Path
from tempfile import TemporaryDirectory
import itertools, random, subprocess
import networkx as nx

# Cover the shared rows first; then route triangle parities BEFORE assigning
# the unshared four-cycle owners. Test the resulting exact matching graphs.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;using P=uint64_t;
const P I=0xfedcba9876543210ULL;
int im(P x,int i){return (x>>(4*i))&15;}
P sw(P x,int i,int j){P a=im(x,i)^im(x,j);return x^(a<<(4*i))^(a<<(4*j));}
P mul(P x,P y){P z=0;for(int i=0;i<16;i++)z|=P(im(y,im(x,i)))<<(4*i);return z;}
P iv(P x){P z=0;for(int i=0;i<16;i++)z|=P(i)<<(4*im(x,i));return z;}
P cy(vector<int>a){P z=I;for(unsigned i=0;i<a.size();i++)z^=P(a[i]^a[(i+1)%a.size()])<<(4*a[i]);return z;}
int ty(P x){int vis=0,k=0;for(int i=0;i<16;i++)if(!(vis>>i&1)){int j=i,l=0;
do{vis|=1<<j;j=im(x,j);l++;}while(j!=i);if(l>5)return -1;if(l>1)k+=1<<(3*(l-2));}return k;}
int hd(P x,P y){P d=x^y;return __builtin_popcountll((d|(d>>1)|(d>>2)|(d>>3))&0x1111111111111111ULL);}
bool shell(int t){return t==512||t==65||t==16||t==10||t==4;}
vector<pair<int,int>> E;int em[120],eid[16][16];
P edge(P x,int e){auto [i,j]=E[e];return sw(x,i,j);}
struct Tr{P x;int mask;array<int,3>d;vector<int>ext;};
vector<Tr>A;vector<P>B;set<P>R;map<P,int> ai;
int outer(P x){for(int i=0;i<16;i++){int j=im(x,i);if(j>i&&im(x,j)==i)return eid[i][j];}return -1;}
struct Hits{
 static const int N=1<<22;vector<P>K=vector<P>(N),V=vector<P>(N);int size=0;
 int home(P z){z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;z^=z>>27;return (z*0x94d049bb133111ebULL)>>42;}
 int pos(P x){int i=home(x);while(K[i]&&K[i]!=x)i=(i+1)&(N-1);return i;}
 P get(P x){return V[pos(x)];}
 void put(P x,P y){int i=pos(x);assert(!K[i]);K[i]=x;V[i]=y;size++;assert(size<N*0.83);}
 void erase(P x){int i=pos(x);assert(K[i]);int j=i;
 for(;;){j=(j+1)&(N-1);if(!K[j])break;int h=home(K[j]);if(((i-h)&(N-1))<((j-h)&(N-1))){K[i]=K[j];V[i]=V[j];i=j;}}
 K[i]=V[i]=0;size--;}
};
struct Row{P x;vector<int>nb;int w=1;bool must;unsigned mask[2]={};};
struct Col{P x;vector<int>h;unsigned mask=0;bool pure=false;int tag=-1;};
struct Run{
 int b;P q,qi;mt19937 g;set<P>C;Hits H;vector<Row>S;
 Run(int b,int seed):b(b),q(b?sw(cy({0,1,2,3}),4,5):cy({0,1,2,3,4})),qi(iv(q)),g(seed){}
 P rel(P x,int r){return r?mul(x,qi):x;}P act(P x,int r){return r?mul(x,q):x;}
 P join(int a,int v,int r){return act(A[a].x^A[v].x^I,r);}
 void add(P x){assert(C.insert(x).second);for(auto [i,j]:E)H.put(sw(x,i,j),x);}
 void del(P x){assert(C.erase(x));for(auto [i,j]:E)H.erase(sw(x,i,j));}
 bool legal(P x,P except=0){for(auto [i,j]:E){P y=H.get(sw(x,i,j));if(y&&y!=except)return false;}return true;}
 bool core(){
 unordered_map<P,int> rid,cid;vector<Col>Z;vector<vector<int>> cut;
 for(P x:R)if(R.count(mul(x,qi))){rid[x]=S.size();S.push_back({x,{},1,ty(x)!=3||ty(mul(x,qi))!=3});}
 for(int r:{0,1})for(P z:B){P y=act(z,r);int t=ty(rel(y,1-r));if(t!=8&&t!=2)continue;
 int k=cut.size();cut.emplace_back();for(auto [i,j]:E)if(im(z,i)==i&&im(z,j)==j)S[rid.at(sw(y,i,j))].mask[r]|=1u<<k;}
 for(int j=0;j<(int)S.size();j++)for(auto [u,v]:E){P x=sw(S[j].x,u,v);
 if(x!=I&&x!=q&&(hd(x,I)<5||hd(x,q)<5))continue;auto [it,f]=cid.emplace(x,Z.size());if(f)Z.push_back({x,{}});
 int k=it->second;Z[k].h.push_back(j);S[j].nb.push_back(k);}
 for(int k=0;k<(int)Z.size();k++){auto &c=Z[k];int t[]={ty(c.x),ty(mul(c.x,qi))};c.pure=t[0]==4&&t[1]==4;
 for(int j:c.h)for(int r:{0,1})if(t[r]==10||t[r]==65)c.mask^=S[j].mask[r];
 for(unsigned m=c.mask;m;m&=m-1)cut[__builtin_ctz(m)].push_back(k);}
 add(I);add(q);unsigned syn=Z[cid[I]].mask^Z[cid[q]].mask;int tick=0;
 for(int stage:{0,1}){bool solved=false;
 for(int it=0;it<80000;it++){vector<int>holes;
 for(int j=0;j<(int)S.size();j++)if((stage||S[j].must)&&!H.get(S[j].x))holes.push_back(j);
 if(holes.empty()&&!syn){solved=true;break;}
 int row=-1,k=-1;
 if(!holes.empty()&&(!syn||g()%10)){row=holes[g()%holes.size()];if(g()%8==0&&S[row].w<40)S[row].w++;}
 else {vector<int>v;for(unsigned m=syn;m;m&=m-1)v.push_back(__builtin_ctz(m));k=v[g()%v.size()];}
 auto &vv=row>=0?S[row].nb:cut[k];int off=g()%vv.size(),winner=-1,bs=-1000000;vector<int>ev;
 for(int j=0;j<min(150,(int)vv.size());j++){int v=vv[(off+j)%vv.size()];auto &c=Z[v];if(C.count(c.x)||(!stage&&c.pure))continue;
 int score=0;unsigned m=syn^c.mask;vector<int>bad;++tick;
 for(int i:c.h)if(stage||S[i].must)score+=S[i].w;
 for(auto [u,h]:E){P y=H.get(sw(c.x,u,h));if(!y)continue;int w=cid.at(y);if(Z[w].tag==tick)continue;Z[w].tag=tick;
 assert(y!=I&&y!=q);bad.push_back(w);m^=Z[w].mask;for(int i:Z[w].h)if(stage||S[i].must)score-=S[i].w;}
 score+=3*(__builtin_popcount(syn)-__builtin_popcount(m));int s=32*score+int(g()%70)-(int)bad.size();
 if(s>bs){bs=s;winner=v;ev=move(bad);}}
 if(winner>=0){for(int w:ev){del(Z[w].x);syn^=Z[w].mask;}add(Z[winner].x);syn^=Z[winner].mask;}}
 if(!solved)return false;}return true;}
 void fives(){
 int n[2]={};for(P x:C)for(int r:{0,1})n[r]+=ty(rel(x,r))==512;
 vector<int>v(16);iota(v.begin(),v.end(),0);
 for(int k=0;n[0]<910||n[1]<910;k++){assert(k<300000);
 int r=n[0]==910?1:n[1]==910?0:k%2;shuffle(v.begin(),v.end(),g);P x=act(cy({v[0],v[1],v[2],v[3],v[4]}),r);
 int t=ty(rel(x,1-r))==512;if(n[1-r]+t>910||!legal(x))continue;add(x);n[r]++;n[1-r]+=t;}}
 bool route(int r){
 vector<int>d(1120,1),order(1120);int n=0;
 for(P x:C){P z=rel(x,r);int t=ty(z);
 if(t==512)for(auto [i,j]:E){P y=sw(z,i,j);if(ty(y)==9)d[ai.at(edge(y,outer(y)))]^=1;}
 if(t==16){n++;for(int i=0;i<16;i++){int j=im(z,i),k=im(z,j);if(j>i&&k>i&&im(z,k)==i)d[ai.at(cy({i,j,k}))]^=1;}}}
 vector<vector<int>>G(1120);vector<vector<char>>adj(1120,vector<char>(1120));
 for(int a=0;a<1120;a++)for(int v=0;v<a;v++)if(!(A[a].mask&A[v].mask)){
 P x=join(a,v,r);int t=ty(rel(x,1-r));if(t==512||t==16||!legal(x))continue;
 G[a].push_back(v);G[v].push_back(a);adj[a][v]=adj[v][a]=1;}
 iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),g);
 stable_sort(order.begin(),order.end(),[&](int a,int v){return G[a].size()<G[v].size();});
 for(auto &v:G)shuffle(v.begin(),v.end(),g);
 for(int pass=0;pass<3;pass++)for(int a:order)if(d[a]){
 vector<int>p(1120,-1),que{a};p[a]=a;int end=-1;
 for(unsigned i=0;i<que.size()&&end<0;i++){int u=que[i];for(int w:G[u])if(p[w]<0&&legal(join(u,w,r))){
 p[w]=u;if(d[w]){end=w;break;}que.push_back(w);}}
 if(end<0)continue;vector<P>tmp;bool ok=true;
 for(int u=end;u!=a;u=p[u]){P x=join(u,p[u],r);if(!legal(x)){ok=false;break;}add(x);tmp.push_back(x);}
 if(ok){d[a]=d[end]=0;n+=tmp.size();}else for(P x:tmp)del(x);}
 int bad=accumulate(d.begin(),d.end(),0);
 for(int it=0;it<130000&&n<1351;it++){
 int k=(1351-n)%3==0?3:4;if(1351-n==5||1351-n<3)break;
 int a=g()%1120;if(G[a].size()<2)continue;int u=G[a][g()%G[a].size()],v=G[a][g()%G[a].size()];if(u==v)continue;
 vector<int>path{a,u};if(k==3){if(!adj[u][v])continue;}else{
 int w=-1,start=g()%G[u].size();for(unsigned l=0;l<G[u].size();l++){int h=G[u][(start+l)%G[u].size()];if(h!=a&&adj[h][v]){w=h;break;}}
 if(w<0)continue;path.push_back(w);}
 path.push_back(v);path.push_back(a);vector<P>tmp;
 for(int j=0;j<k;j++){P x=join(path[j],path[j+1],r);if(!legal(x))break;add(x);tmp.push_back(x);}
 if((int)tmp.size()==k)n+=k;else for(P x:tmp)del(x);}
 printf("root %d remaining predicted odd layers %d; 33 count %d\n",r,bad,n);return !bad;}
 bool fours(){
 set<P>F=C;struct Frow{P x;int r,m;};vector<Frow>rs;vector<int>ord(120);iota(ord.begin(),ord.end(),0);
 for(P z:R)if(ty(z)==64){int m=0;for(int i=0;i<16;i++)if(im(z,i)!=i)m|=1<<i;for(int r:{0,1})rs.push_back({act(z,r),r,m});}
 for(int pass=0;pass<45;pass++){shuffle(rs.begin(),rs.end(),g);int miss=0,stuck=0;
 for(auto s:rs){if(H.get(s.x))continue;miss++;shuffle(ord.begin(),ord.end(),g);P best=0;int cost=4;vector<P>ev;
 for(int e:ord){if(em[e]&s.m)continue;P x=edge(s.x,e);int t=ty(rel(x,1-s.r));if(t==512||t==16)continue;
 vector<P>bad;bool ok=true;for(auto [i,j]:E){P y=H.get(sw(x,i,j));if(!y)continue;if(F.count(y)){ok=false;break;}
 if(find(bad.begin(),bad.end(),y)==bad.end())bad.push_back(y);if((int)bad.size()>=cost){ok=false;break;}}
 if(ok){best=x;cost=bad.size();ev=bad;if(!cost)break;}}
 if(best){for(P y:ev)del(y);add(best);}else stuck++;}
 if(!miss)break;if(stuck==miss)return false;}
 for(auto s:rs)if(!H.get(s.x))return false;
 for(int r:{0,1}){vector<int>h(120);
 for(P x:C){P z=rel(x,r);int t=ty(z);if(t==65)h[outer(z)]++;
 if(t==512)for(int i=0;i<16;i++)if(im(z,i)!=i)h[eid[i][im(z,i)]]++;}
 for(int pass=0;pass<25;pass++){vector<P>v(C.begin(),C.end());shuffle(v.begin(),v.end(),g);
 for(P x:v){if(!C.count(x)||F.count(x))continue;P z=rel(x,r);if(ty(z)!=65)continue;
 int t=ty(rel(x,1-r));if(t==512||t==16||t==65)continue;int e=outer(z);if(h[e]%3==1)continue;
 P s=edge(x,e),sr=edge(z,e);shuffle(ord.begin(),ord.end(),g);
 for(int f:ord){if(f==e||h[f]%3==1)continue;auto [u,v]=E[f];if(im(sr,u)!=u||im(sr,v)!=v)continue;
 P y=edge(s,f);int w=ty(rel(y,1-r));if(w==512||w==16||w==65||!legal(y,x))continue;
 del(x);add(y);h[e]--;h[f]++;break;}}
 if(all_of(h.begin(),h.end(),[](int h){return h%3==1;}))break;}}
 for(auto s:rs)assert(H.get(s.x));for(auto &s:S)assert(H.get(s.x));return true;}
 void graphs(int r){
 FILE*out=fopen(("g"+to_string(b)+to_string(r)).c_str(),"wb");assert(out);
 auto W=[&](int x){uint16_t w=x;fwrite(&w,2,1,out);};
 int h1[120]={},h2[14400]={},faces=0,rem=0,odd=0;
 for(P x:C){P z=rel(x,r);int t=ty(z);if(t!=65&&t!=10)continue;
 for(auto [i,j]:E){P s=sw(z,i,j);if(ty(s)!=3)continue;
 vector<int>M;for(int u=0;u<16;u++)if(im(s,u)>u&&im(s,im(s,u))==u)M.push_back(eid[u][im(s,u)]);
 assert(M.size()==3);faces++;for(int e:M){h1[e]++;for(int f:M)if(e<f)h2[120*e+f]^=1;}}}
 for(auto &a:A){vector<int>v,L,X;P z=act(a.x,r);for(int e:a.ext)if(!H.get(edge(z,e)))v.push_back(e);
 rem+=v.size();odd+=v.size()%2;for(int d:a.d){h1[d]+=v.size()/2;
 for(int e:v)h2[120*min(d,e)+max(d,e)]^=1;}
 for(int e:v)for(int f:v)if(e<f&&!(em[e]&em[f])){P x=edge(edge(z,e),f);if(!legal(x))continue;
 (shell(ty(rel(x,1-r)))?X:L).push_back(120*e+f);}
 for(auto *w:{&v,&L,&X}){W(w->size());for(int j:*w)W(j);}}
 W(count(h2,h2+14400,1));for(int i=0;i<14400;i++)if(h2[i])W(i);
 fclose(out);printf("root %d unpaired rows %d odd layers %d, projected residual %d and j1 violations %td%s\n",r,rem,odd,120120-faces-3*(rem/2),
 count_if(h1,h1+120,[](int n){return (3003-n)%3!=0;}),odd?" (incomplete parity)":"");}
 bool run(){if(!core())return false;fives();route(0);route(1);if(!fours()){puts("frozen-seed four cover incomplete");return false;}
 assert(H.size==120*(int)C.size());printf("verified common seed %zu centers %d distinct products; all %zu shared and all 4-cycle rows covered\n",C.size(),H.size,S.size());
 for(int r:{0,1})graphs(r);return true;}
};
int main(){
 setbuf(stdout,nullptr);for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){int k=E.size();em[k]=(1<<i)|(1<<j);eid[i][j]=eid[j][i]=k;E.emplace_back(i,j);}
 for(int e=0;e<120;e++)for(int f=0;f<e;f++)if(!(em[e]&em[f]))B.push_back(edge(edge(I,e),f));
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)for(int k=j+1;k<16;k++)for(int rev:{0,1}){
 Tr t{rev?cy({i,k,j}):cy({i,j,k}),(1<<i)|(1<<j)|(1<<k),{eid[i][j],eid[i][k],eid[j][k]},{}};
 for(int e=0;e<120;e++)if(!(em[e]&t.mask))t.ext.push_back(e);ai[t.x]=A.size();A.push_back(t);}
 for(auto &a:A)for(auto [i,j]:E)R.insert(sw(a.x,i,j));for(P x:B)for(auto [i,j]:E)R.insert(sw(x,i,j));
 for(int b:{0,1})for(int rep=0;rep<4;rep++){printf("BRANCH %d trial %d\n",b,rep);Run s(b,17600+2*rep+b);if(s.run())break;}}
'''
E=list(itertools.combinations(range(16),2))
ci={v:i for i,v in enumerate(120*e+f for e,f in itertools.combinations(range(120),2)
                              if set(E[e]).isdisjoint(E[f]))}
def examine(p):
    w=iter(memoryview(p.read_bytes()).cast('H'))
    def chunk(): return [next(w) for _ in range(next(w))]
    layers=[(chunk(),chunk(),chunk()) for _ in range(1120)]
    target=sum(1<<ci[c] for c in chunk()); assert next(w,None) is None
    def ix(a,b): return ci[120*min(a,b)+max(a,b)]
    rng=random.Random(176); rank={}; switches=[]; rhs=target; res=[0]*4
    def reduce(x):
        while x and (k:=x.bit_length()) in rank: x^=rank[k]
        return x
    for v,L,X in layers:
        G=nx.Graph(); G.add_nodes_from(v); rng.shuffle(L)
        G.add_edges_from(divmod(code,120) for code in L)
        M=sorted(tuple(sorted(e)) for e in nx.max_weight_matching(G,maxcardinality=True))
        defect=len(v)-2*len(M)
        res[0]+=bool(defect); res[1]+=defect
        if defect and X:
            XG=G.copy(); XG.add_edges_from(divmod(code,120) for code in X)
            defect=len(v)-2*len(nx.max_weight_matching(XG,maxcardinality=True))
        res[2]+=bool(defect); res[3]+=defect
        for a,b in M: rhs^=1<<ix(a,b)
        alt=[]
        for i,j in itertools.combinations(range(len(M)),2):
            a,b=M[i]; c,d=M[j]
            for u,z in ((c,d),(d,c)):
                if G.has_edge(a,u) and G.has_edge(b,z):
                    alt.append((i,j,sum(1<<ix(*e) for e in (M[i],M[j],(a,u),(b,z)))))
        switches.append(alt)
    print(p.name,"[imperfect layers, unmatched vertices] private/all",res,flush=True)
    for alt in switches:
        rng.shuffle(alt); used=set()
        for i,j,c in alt:
            if i in used or j in used: continue
            z=reduce(c)
            if z: rank[z.bit_length()]=z; used.update((i,j))
    print("base j2 defects",rhs.bit_count(),"disjoint switch rank",len(rank),
          "target reached",not reduce(rhs),flush=True)
    for alt in switches:
        for i,j,c in alt:
            z=reduce(c)
            if z: rank[z.bit_length()]=z
    print("all quadrilateral rank",len(rank),"affine target reached",not reduce(rhs),flush=True)
with TemporaryDirectory() as d:
    p=Path(d)/"main.cpp"; p.write_text(src); exe=str(p.with_suffix(""))
    subprocess.run(["g++","-std=c++17","-O3",str(p),"-o",exe],check=True)
    subprocess.run([exe],cwd=d,timeout=185,check=True)
    for f in sorted(Path(d).glob("g??")): examine(f)
```
