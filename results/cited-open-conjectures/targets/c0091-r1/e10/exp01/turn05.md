```python
import itertools as it
import networkx as nx
import subprocess
import tempfile
from pathlib import Path

def core():
    g = nx.Graph([(0, 1)])
    for w, (a, b) in enumerate([(0,2),(0,3),(1,2),(1,3),(2,3)], 4):
        g.add_edges_from([(a,w),(w,b)])
    return g

h = core()
nx.add_cycle(h, range(9,14))
j = nx.Graph()
for c in [(0,1,2),(5,8,9),(3,6,4,7)]:
    nx.add_cycle(j,c)
sh = []
for tag,g,joins in [('H',h,[(i,i+5) for i in range(4,9)]),
                    ('J',j,[(0,3),(1,4),(2,5),(6,8),(7,9)])]:
    g.add_edges_from(joins)
    for cut in it.combinations(range(5),3):
        s = g.copy()
        s.remove_edges_from(joins[k] for k in cut)
        if nx.is_connected(s) and not any(nx.is_isomorphic(s,o) for _,o in sh):
            sh.append((tag+''.join(map(str,cut)),s))
for name,g,t in [('P',nx.cycle_graph(5),0),('K02',core(),4),('K23',core(),8)]:
    n=len(g)
    nx.add_cycle(g,[n,n+1,n+2])
    g.add_edge(t,n)
    sh.append((name,g))
data = [str(len(sh))]
for name,g in sh:
    p=sorted(v for v,d in g.degree if d==2)
    data.append(' '.join(map(str,[name,len(g),g.number_of_edges(),*p])))
    data.extend(f'{a} {b}' for a,b in g.edges)

src = r'''
#include <bits/stdc++.h>
using namespace std;
using B=unsigned char;
using U=uint64_t;
using P=array<int,6>;
using A=array<int,4>;
constexpr int F=20736, N=2985984, K=160;
using Tab=array<B,F>;
int l[12],r[12],en[4][4],rv[12],idle[7],wt[]={248832,20736,1728,144,12,1};
int orbit[N],nor,sa[F],ar[F],pw[]={1728,144,12,1};
array<B,4> dig[F];
int pairid[4][4], locs[6][4], flips[4][4];
unsigned short pre[6][F][4], flipidx[4][F];
bool cyl[F];
int code(const A&a){return ((a[0]*12+a[1])*12+a[2])*12+a[3];}
void init(){
 int n=0;for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b){l[n]=a;r[n]=b;en[a][b]=n++;}
 for(int j=0;j<12;j++)rv[j]=en[r[j]][l[j]];
 int dd[]={en[0][1],en[0][2],en[1][0],en[1][2],en[2][0],en[2][1],en[2][3]};
 copy(dd,dd+7,idle);
 memset(orbit,-1,sizeof(orbit)); A perm{0,1,2,3}; vector<array<int,12>> pm;
 do{array<int,12> m;for(int k=0;k<12;k++)m[k]=en[perm[l[k]]][perm[r[k]]];pm.push_back(m);}
 while(next_permutation(perm.begin(),perm.end()));
 for(int i=0;i<N;i++)if(orbit[i]<0){
   P row;int q=i;for(int k=5;k>=0;k--){row[k]=q%12;q/=12;}
   for(auto&m:pm){int z=0;for(int a:row)z=z*12+m[a];orbit[z]=nor;}nor++;
 }
 vector<int> v(F);iota(v.begin(),v.end(),0);mt19937 rng(41871);shuffle(v.begin(),v.end(),rng);
 for(int z=0;z<F;z++){sa[v[z]]=z;ar[z]=v[z];int q=v[z];for(int k=3;k>=0;k--){dig[z][k]=q%12;q/=12;}
   cyl[z]=l[dig[z][0]]!=l[dig[z][1]] && l[dig[z][2]]!=l[dig[z][3]];}
 int t=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,t++){
   pairid[i][j]=pairid[j][i]=t;int *p=locs[t];p[0]=i;p[1]=j;int k=2;
   for(int a=0;a<4;a++)if(a!=i&&a!=j)p[k++]=a;
   for(int z=0;z<F;z++){
     auto q=dig[z];int b=l[q[0]],x=r[q[0]],d=l[q[1]],y=r[q[1]],m=0;
     if(b!=d)for(int a=0;a<4;a++)for(int c=0;c<4;c++)
       if(a!=b&&c!=d&&__builtin_popcount((1<<a)|(1<<d)|(1<<x))==2&&
          __builtin_popcount((1<<c)|(1<<b)|(1<<y))==2){
         A u;u[p[0]]=en[a][b];u[p[1]]=en[c][d];u[p[2]]=q[2];u[p[3]]=q[3];
         pre[t][z][m++]=sa[code(u)];
       }
     assert(m==0||m==4);if(!m)fill(pre[t][z],pre[t][z]+4,F);
   }
 }
 for(int k=0;k<4;k++){
   int *p=flips[k];p[0]=k&1;p[1]=1-p[0];p[2]=2+(k>>1);p[3]=5-p[2];
   for(int z=0;z<F;z++){A q;for(int i=0;i<4;i++)q[p[i]]=dig[z][i];flipidx[k][z]=sa[code(q)];}
 }
}
struct Shore{
 string name;int n;P ports;vector<vector<int>> adj;vector<int> col,order;vector<B> base;
 void extend(int i,int q){
   if(i==6){base[orbit[q]]=1;return;}
   int v=ports[i],a=col[adj[v][0]],b=col[adj[v][1]];
   for(int x=0;x<4;x++)if(x!=col[v]&&__builtin_popcount((1<<x)|(1<<a)|(1<<b))==2)
     extend(i+1,q*12+en[col[v]][x]);
 }
 void dfs(int d,int mx){
   if(d==n){extend(0,0);return;}int v=order[d];
   for(int a=0;a<min(4,mx+2);a++){
     col[v]=a;bool ok=true;for(int u:adj[v]){
       if(col[u]==a){ok=false;break;}if(adj[u].size()==3){
         int mask=0;bool all=true;for(int w:adj[u])if(col[w]<0)all=false;else mask|=1<<col[w];
         if(all&&__builtin_popcount(mask)!=2){ok=false;break;}}
     }
     if(ok)dfs(d+1,max(mx,a));col[v]=-1;
   }
 }
 void read(){
   int m;cin>>name>>n>>m;for(int&v:ports)cin>>v;adj.resize(n);
   while(m--){int u,v;cin>>u>>v;adj[u].push_back(v);adj[v].push_back(u);}
   col.assign(n,-1);while(int(order.size())<n){
     int best=-1,score=-1;for(int v=0;v<n;v++)if(col[v]<0){int s=adj[v].size();
       for(int u:adj[v])s+=10*(col[u]>=0);if(s>score){best=v;score=s;}}
     col[best]=0;order.push_back(best);}
   fill(col.begin(),col.end(),-1);base.assign(nor,0);dfs(0,-1);
 }
};
vector<Shore> shores;
struct Layout{
 int s;P p;array<int,7> off;bool back;
 Layout(int s,P p,bool b):s(s),p(p),back(b){
   for(int h=0;h<7;h++)off[h]=wt[p[4]]*(b?rv[0]:0)+wt[p[5]]*(b?rv[idle[h]]:idle[h]);
 }
 B row(int z)const{
   int q=0;for(int k=0;k<4;k++){int a=dig[z][k];q+=wt[p[k]]*(back?rv[a]:a);}
   B m=0;auto&b=shores[s].base;for(int h=0;h<7;h++)m|=b[orbit[q+off[h]]]<<h;return m;
 }
};
struct Right{Layout lay;array<B,K> head;Right(Layout a):lay(a){for(int z=0;z<K;z++)head[z]=a.row(z);}};
vector<Right> rights;
B safeCyl=0;
void rightinit(){
 for(int i=0;i<(int)shores.size();i++){P p{0,1,2,3,4,5};do{rights.emplace_back(Layout(i,p,true));}
 while(next_permutation(p.begin(),p.end()));}
 // Sufficient all-length certificates, one fixed labelled idle pattern at a time.
 // It suffices to check the first matching: the right library contains all port orders.
 safeCyl=127;
 for(auto&v:rights){
   int found=0;for(int z=0;z<K;z++)if(cyl[z])found|=v.head[z];
   for(int z=K;z<F && (found&safeCyl)!=safeCyl;z++)if(cyl[z])found|=v.lay.row(z);
   safeCyl &= found;
 }
 assert(safeCyl&4);
 cout<<"canonical six-pair rows "<<nor<<", right orders "<<rights.size()
     <<", individually sufficient cylinder-pattern mask "<<int(safeCyl)<<endl;
}
bool cylinder(const Tab&b){
 int h=safeCyl;for(int z=0;z<F&&h;z++)if(cyl[z])h&=b[z];return h;
}
int missingRight(const Tab&b,long long&slow){
 for(int i=0;i<(int)rights.size();i++){
   auto&v=rights[i];int z=0;while(z<K&&!(b[z]&v.head[z]))z++;
   if(z<K)continue;slow++;while(z<F&&!(b[z]&v.lay.row(z)))z++;if(z==F)return i;
 }
 return -1;
}
bool subset(const Tab&a,const Tab&b){
 for(int z=0;z<F;z+=8){U x,y;memcpy(&x,a.data()+z,8);memcpy(&y,b.data()+z,8);if(x&~y)return false;}
 return true;
}
int canonical(Tab&b){
 int best=0;for(int k=1;k<4;k++)for(int z=0;z<F;z++){
   int d=int(b[flipidx[k][z]])-int(b[flipidx[best][z]]);if(d){if(d<0)best=k;break;}
 }
 if(best){Tab a=b;for(int z=0;z<F;z++)b[z]=a[flipidx[best][z]];}return best;
}
struct Node{unique_ptr<Tab>b;int mass,seed;string word;A axes;};
void search(string tag,vector<Layout> seeds,int cap,double seconds){
 vector<Node> nodes;int live=0;
 long long dom=0,dead=0,cy=0,expanded=0,ext=0,slow=0;int depth=-1;
 auto insert=[&](Tab&b,int seed,string word,A axes){
   int m=0;for(B x:b)m+=__builtin_popcount(x);
   for(auto&v:nodes)if(v.b&&v.mass<=m&&subset(*v.b,b)){dom++;return;}
   for(auto&v:nodes)if(v.b&&m<v.mass&&subset(b,*v.b)){v.b.reset();live--;dead++;}
   nodes.push_back({make_unique<Tab>(b),m,seed,word,axes});live++;
 };
 for(int i=0;i<(int)seeds.size();i++){Tab b;for(int z=0;z<F;z++)b[z]=seeds[i].row(z);
   insert(b,i,"",{0,1,2,3});}
 auto start=chrono::steady_clock::now();size_t k=0;
 for(;k<nodes.size();k++){
   if(!nodes[k].b)continue;
   if(live>=cap||chrono::duration<double>(chrono::steady_clock::now()-start).count()>seconds)break;
   auto&v=nodes[k];Tab b=*v.b;int seed=v.seed;string word=v.word;A axes=v.axes;
   depth=word.size();expanded++;
   int bad=missingRight(b,slow);
   if(bad>=0){auto&L=seeds[seed];auto&R=rights[bad].lay;
     cout<<"FOUR-FAIL "<<shores[L.s].name<<" left port indices ";for(int a:L.p)cout<<a;
     cout<<" word "<<word<<" final axes ";for(int a:axes)cout<<a;
     cout<<" right "<<shores[R.s].name<<" port indices ";for(int a:R.p)cout<<a;cout<<endl;return;}
   array<B,F+1> padded{};copy(b.begin(),b.end(),padded.begin());
   for(int t=0;t<6;t++){
     ext++;Tab q;for(int z=0;z<F;z++){auto*p=pre[t][z];q[z]=padded[p[0]]|padded[p[1]]|padded[p[2]]|padded[p[3]];}
     if(cylinder(q)){cy++;continue;}
     int f=canonical(q);A next;
     for(int i=0;i<4;i++)next[i]=axes[locs[t][flips[f][i]]];
     int letter=pairid[axes[locs[t][0]]][axes[locs[t][1]]];
     insert(q,seed,word+char('0'+letter),next);
   }
 }
 cout<<tag<<" "<<(k==nodes.size()?"SATURATED":"bounded")
     <<" seeds="<<seeds.size()<<" expanded="<<expanded<<" last-depth="<<depth
     <<" extensions="<<ext<<" cylinder="<<cy<<" dominated="<<dom
     <<" removed="<<dead<<" minimal-live="<<live<<" exact-right-orders-checked="<<expanded*rights.size()
     <<" full-row-fallbacks="<<slow<<endl;
}
int main(){
 init();int n;cin>>n;shores.resize(n);for(auto&s:shores)s.read();rightinit();
 vector<Layout> all;P id{0,1,2,3,4,5};
 for(int s=0;s<n;s++){
   for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){P p;int k=0;
     for(int v=0;v<6;v++)if(v!=i&&v!=j)p[k++]=v;p[4]=i;p[5]=j;all.emplace_back(s,p,false);}
   if(shores[s].name=="P"||shores[s].name=="J013"||shores[s].name=="H012"||shores[s].name=="K02")
     search(shores[s].name+" sorted",{Layout(s,id,false)},4200,24);
 }
 search("all shores all idle choices",all,5400,112);
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/'a.cpp').write_text(src)
    subprocess.run(['g++','-std=c++17','-O3','-march=native',str(p/'a.cpp'),'-o',str(p/'a')],check=True)
    subprocess.run([str(p/'a')],input='\n'.join(data)+'\n',text=True,check=True)
```
