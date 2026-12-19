```python
import itertools as I, networkx as nx, subprocess, tempfile
from pathlib import Path

def core():
    g=nx.Graph([(0,1)])
    for w,(u,v) in enumerate([(0,2),(0,3),(1,2),(1,3),(2,3)],4):
        g.add_edges_from([(u,w),(w,v)])
    return g
h=core(); nx.add_cycle(h,range(9,14))
j=nx.Graph()
for vs in [(0,1,2),(5,8,9),(3,6,4,7)]: nx.add_cycle(j,vs)
sh=[]
for tag,g,e in [('H',h,[(i,i+5) for i in range(4,9)]),('J',j,[(0,3),(1,4),(2,5),(6,8),(7,9)])]:
    g.add_edges_from(e)
    for cut in I.combinations(range(5),3):
        q=g.copy(); q.remove_edges_from(e[i] for i in cut)
        if nx.is_connected(q) and not any(nx.is_isomorphic(q,o) for _,o in sh):
            sh.append((tag+''.join(map(str,cut)),q))
for tag,g,t in [('P',nx.cycle_graph(5),0),('K02',core(),4),('K23',core(),8)]:
    n=len(g); nx.add_cycle(g,[n,n+1,n+2]); g.add_edge(t,n); sh.append((tag,g))
data=[str(len(sh))]
for tag,g in sh:
    p=sorted(v for v,d in g.degree if d==2)
    aut=list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    idle=[(i,j) for i,j in I.combinations(range(6),2) if
          (i,j)==min(tuple(sorted((p.index(a[p[i]]),p.index(a[p[j]])))) for a in aut)]
    data.append(' '.join(map(str,[tag,len(g),g.number_of_edges(),*p])))
    data.extend(f'{u} {v}' for u,v in g.edges)
    data.append(str(len(idle))); data.extend(f'{i} {j}' for i,j in idle)

src=r'''
#include <bits/stdc++.h>
using namespace std;
using B=uint8_t;using U=uint64_t;using P=array<int,6>;using A=array<int,4>;
constexpr int F=20736,N=2985984,K=128;
using T=array<B,F>;
const int wt[]={248832,20736,1728,144,12,1};
int l[12],r[12],en[4][4],rev[12],idle[7],axe[6][4],pi[4][4];
int row[144][4],sample[K],safe=127;
unsigned short reord[6][F],fl[4][F];
A dig[F];B cyl[F],pc[128];
void init(){
 int n=0;for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b){l[n]=a;r[n]=b;en[a][b]=n++;}
 for(int j=0;j<12;j++)rev[j]=en[r[j]][l[j]];
 int ds[]={0,en[0][2],en[1][0],en[1][2],en[2][0],en[2][1],en[2][3]};
 copy(ds,ds+7,idle);
 for(int z=0;z<F;z++){int q=z;for(int i=3;i>=0;i--){dig[z][i]=q%12;q/=12;}
 cyl[z]=l[dig[z][0]]!=l[dig[z][1]]&&l[dig[z][2]]!=l[dig[z][3]];}
 for(int k=0;k<144;k++){int b=l[k/12],x=r[k/12],d=l[k%12],y=r[k%12],s=0;
 if(b!=d)for(int a=0;a<4;a++)for(int c=0;c<4;c++)
 if(a!=b&&c!=d&&__builtin_popcount((1<<a)|(1<<d)|(1<<x))==2&&
 __builtin_popcount((1<<c)|(1<<b)|(1<<y))==2)row[k][s++]=12*en[a][b]+en[c][d];
 assert(s==0||s==4);if(!s)row[k][0]=-1;}
 int t=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,t++){
 int*p=axe[t];p[0]=i;p[1]=j;int k=2;for(int a=0;a<4;a++)if(a!=i&&a!=j)p[k++]=a;
 for(int z=0;z<F;z++){A q;for(int a=0;a<4;a++)q[p[a]]=dig[z][a];
 reord[t][z]=((q[0]*12+q[1])*12+q[2])*12+q[3];}}
 for(int f=0;f<4;f++){int*p=pi[f];p[0]=f&1;p[1]=1-p[0];p[2]=2+f/2;p[3]=5-p[2];
 for(int z=0;z<F;z++){auto&q=dig[z];fl[f][z]=((q[p[0]]*12+q[p[1]])*12+q[p[2]])*12+q[p[3]];}}
 vector<int> v(F);iota(v.begin(),v.end(),0);mt19937 rng(41871);shuffle(v.begin(),v.end(),rng);
 copy_n(v.begin(),K,sample);for(int k=0;k<128;k++)pc[k]=__builtin_popcount(k);
}
struct Shore{
 string name;int n;P p;vector<vector<int>> adj;vector<int> order,c;vector<B> base;vector<pair<int,int>> seeds;
 void ext(int i,int q){
 if(i==6){base[q]=1;return;}int v=p[i],a=c[adj[v][0]],b=c[adj[v][1]];
 for(int x=0;x<4;x++)if(x!=c[v]&&__builtin_popcount((1<<a)|(1<<b)|(1<<x))==2)ext(i+1,q*12+en[c[v]][x]);}
 void dfs(int d){
 if(d==n){ext(0,0);return;}int v=order[d];for(int a=0;a<4;a++){
 c[v]=a;bool ok=true;for(int u:adj[v]){if(c[u]==a){ok=false;break;}if(adj[u].size()==3){
 int mask=0;bool all=true;for(int w:adj[u])if(c[w]<0)all=false;else mask|=1<<c[w];
 if(all&&__builtin_popcount(mask)!=2){ok=false;break;}}}if(ok)dfs(d+1);c[v]=-1;}}
 void read(){int m;cin>>name>>n>>m;for(int&v:p)cin>>v;adj.resize(n);
 while(m--){int u,v;cin>>u>>v;adj[u].push_back(v);adj[v].push_back(u);}
 cin>>m;while(m--){int i,j;cin>>i>>j;seeds.push_back({i,j});}
 c.assign(n,-1);while((int)order.size()<n){int best=-1,sc=-1;for(int v=0;v<n;v++)if(c[v]<0){
 int s=adj[v].size();for(int u:adj[v])s+=10*(c[u]>=0);if(s>sc){sc=s;best=v;}}
 c[best]=0;order.push_back(best);}fill(c.begin(),c.end(),-1);base.resize(N);dfs(0);}
};
vector<Shore> sh;
struct Lay{
 int s;P p;bool back;int off[7];
 Lay(int s,P p,bool b):s(s),p(p),back(b){for(int h=0;h<7;h++)
 off[h]=wt[p[4]]*(b?rev[0]:0)+wt[p[5]]*(b?rev[idle[h]]:idle[h]);}
 B get(int z)const{int q=0;for(int i=0;i<4;i++){int a=dig[z][i];q+=wt[p[i]]*(back?rev[a]:a);}
 B m=0;auto*b=sh[s].base.data()+q;for(int h=0;h<7;h++)m|=b[off[h]]<<h;return m;}
};
vector<Lay> R;
using Dict=array<array<U,128>,K>;
vector<Dict> cover;
void rinit(){
 for(int s=0;s<(int)sh.size();s++){P p{0,1,2,3,4,5};do{R.emplace_back(s,p,true);}while(next_permutation(p.begin(),p.end()));}
 cover.resize((R.size()+63)/64);
 for(int h=0;h<(int)R.size();h++){
 auto&v=R[h];int found=0;for(int k=0;k<K;k++){
 int z=sample[k],m=v.get(z);if(cyl[z])found|=m;
 for(int a=m;a;a&=a-1)cover[h/64][k][a&-a]|=1ULL<<(h%64);}
 for(int z=0;z<F&&(found&safe)!=safe;z++)if(cyl[z])found|=v.get(z);
 safe&=found;
 }
 for(auto& d:cover)for(auto& x:d)for(int a=1;a<128;a++)x[a]=x[a&-a]|x[a&(a-1)];
 cout<<"right orders "<<R.size()<<" cylinder mask "<<safe<<endl;assert(safe==30);
}
long long comparisons=0,fallback=0;
int miss(const T&b){
 B m[K];for(int k=0;k<K;k++)m[k]=b[sample[k]];
 for(int g=0;g<(int)cover.size();g++){int n=min<int>(64,R.size()-64*g);
 U rem=n==64?~0ULL:(1ULL<<n)-1;auto&d=cover[g];for(int k=0;k<K&&rem;k++)rem&=~d[k][m[k]];
 for(;rem;rem&=rem-1){int h=64*g+__builtin_ctzll(rem);fallback++;int z=0;while(z<F&&!(b[z]&R[h].get(z)))z++;if(z==F)return h;}}
 comparisons+=R.size();return -1;
}
void act(const T&b,int t,T&q){
 T tmp;const B*p=b.data();if(t){for(int z=0;z<F;z++)tmp[z]=b[reord[t][z]];p=tmp.data();}
 for(int i=0;i<144;i++){B*d=q.data()+144*i;int*u=row[i];if(u[0]<0){memset(d,0,144);continue;}
 const B*a=p+144*u[0],*b0=p+144*u[1],*c=p+144*u[2],*e=p+144*u[3];
 for(int k=0;k<144;k++)d[k]=a[k]|b0[k]|c[k]|e[k];}
}
bool cylinder(const T&b){int h=safe;for(int k=0;k<K&&h;k++)if(cyl[sample[k]])h&=b[sample[k]];
 for(int z=0;z<F&&h;z++)if(cyl[z])h&=b[z];return h;}
int canonical(T&b){int f=0;for(int k=1;k<4;k++){int d=0;
 for(int i=0;i<K&&!d;i++)d=int(b[fl[k][sample[i]]])-b[fl[f][sample[i]]];
 for(int z=0;z<F&&!d;z++)d=int(b[fl[k][z]])-b[fl[f][z]];if(d<0)f=k;}
 if(f){T c=b;for(int z=0;z<F;z++)b[z]=c[fl[f][z]];}return f;}
using Sig=array<U,8>;
Sig sig(const T&b){Sig a{};for(int i=0;i<64;i++)a[i/8]|=U(b[sample[i]])<<(8*(i%8));return a;}
bool sub(const T&a,const T&b){for(int z=0;z<F;z+=8){U x,y;memcpy(&x,&a[z],8);memcpy(&y,&b[z],8);if(x&~y)return false;}return true;}
struct Node{int mass;Sig s;unique_ptr<T> b;string path;A axes;};
bool dominates(const vector<Node>& ns,const T&b,int mass,const Sig& s){
 for(auto&v:ns)if(v.mass<=mass){int i=0;while(i<8&&!(v.s[i]&~s[i]))i++;if(i==8&&sub(*v.b,b))return true;}return false;
}
vector<Node> bank;long long expanded=0,steps=0,hits=0,subs=0;int deepest=0;
bool search(Lay L,int limit,double secs){
 vector<Node> ns;T b;for(int z=0;z<F;z++)b[z]=L.get(z);
 auto add=[&](T&b,string word,A axes){
 int m=0;for(B u:b)m+=pc[u];auto s=sig(b);
 if(dominates(bank,b,m,s)||dominates(ns,b,m,s)){subs++;return;}
 ns.push_back({m,s,make_unique<T>(b),word,axes});};
 add(b,"",{0,1,2,3});auto start=chrono::steady_clock::now();
 for(size_t i=0;i<ns.size();i++){
 if(int(ns.size())>=limit||chrono::duration<double>(chrono::steady_clock::now()-start).count()>secs)return false;
 T&cur=*ns[i].b;string path=ns[i].path;A axes=ns[i].axes;expanded++;deepest=max<int>(deepest,path.size());
 int fail=miss(cur);if(fail>=0){auto&v=R[fail];cout<<"FOUR-FAIL "<<sh[L.s].name<<" left=";
 for(int a:L.p)cout<<a;cout<<" word="<<path<<" axes=";for(int a:axes)cout<<a;
 cout<<" right="<<sh[v.s].name<<" order=";for(int a:v.p)cout<<a;cout<<endl;exit(0);}
 for(int t=0;t<6;t++){steps++;T q;act(cur,t,q);if(cylinder(q)){hits++;continue;}
 int f=canonical(q);A next;for(int k=0;k<4;k++)next[k]=axes[axe[t][pi[f][k]]];
 int x=axes[axe[t][0]],y=axes[axe[t][1]];if(x>y)swap(x,y);
 int letter=0;while(axe[letter][0]!=x||axe[letter][1]!=y)letter++;
 add(q,path+char('0'+letter),next);}
 }
 // Only completed induction proofs enter the reusable bank. Retain the
 // sparsest few nodes per seed; omitting the others cannot create a hit.
 sort(ns.begin(),ns.end(),[](auto&a,auto&b){return a.mass<b.mass;});
 int k=0;for(auto&v:ns){if(k==30)break;if(!dominates(bank,*v.b,v.mass,v.s)){bank.push_back(move(v));k++;}}
 return true;
}
int main(){init();int n;cin>>n;sh.resize(n);for(auto&s:sh)s.read();rinit();
 auto start=chrono::steady_clock::now();int done=0,need=0;for(auto&s:sh)need+=s.seeds.size();
 // Dense H shores first; their closures can then prune subsequent seeds.
 for(int i=0;i<n;i++){string pass,pending;for(auto [a,b]:sh[i].seeds){P p;int k=0;
 for(int v=0;v<6;v++)if(v!=a&&v!=b)p[k++]=v;p[4]=a;p[5]=b;string id=to_string(a)+to_string(b)+" ";
 double elapsed=chrono::duration<double>(chrono::steady_clock::now()-start).count();
 if(elapsed<243&&search(Lay(i,p,false),9000,min(10.0,245-elapsed))){pass+=id;done++;}else pending+=id;
 }
 cout<<sh[i].name<<" certified ["<<pass<<"] pending ["<<pending<<"]"
 <<" cumulative expanded "<<expanded<<" bank "<<bank.size()<<endl;}
 cout<<"certified idle-choice orbits "<<done<<"/"<<need<<"; expansions "<<expanded<<" transitions "<<steps
 <<" cylinder "<<hits<<" subset "<<subs<<" max expanded depth "<<deepest
 <<" exact comparisons "<<comparisons<<" fallback "<<fallback<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td); (p/'q.cpp').write_text(src)
    subprocess.run(['g++','-std=c++17','-O3','-march=native',str(p/'q.cpp'),'-o',str(p/'q')],check=True)
    subprocess.run([str(p/'q')],input='\n'.join(data)+'\n',text=True,check=True)
```
