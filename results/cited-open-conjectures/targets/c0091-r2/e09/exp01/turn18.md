```python
import itertools, subprocess, tempfile
from pathlib import Path
from math import comb

def norm(t):
    m={c:i for i,c in enumerate(dict.fromkeys(t))}
    return tuple(m[c] for c in t)

states=sorted({norm(t) for t in itertools.product(range(6),repeat=6)
               if all(t[i]!=t[i+1] for i in (0,2,4))})
ids={t:i for i,t in enumerate(states)}
pm=[[ids[norm(tuple(x for j in p for x in t[2*j:2*j+2]))] for t in states]
    for p in itertools.permutations(range(3))]
cores=[int(x,16) for x in "182 300180603000000 14000000000064040 18003000000000000000 180160000000000000 800180800000 20050010210c30".split()]
bare=cores[0]
# need[q][j] is the preimage in the sorted port ordering of core j+1
# in ordering q. Satisfaction by a different core in each ordering is OK.
need=[[sum(1<<i for i,j in enumerate(p) if m>>j&1) for m in cores[1:]] for p in pm]
profiles=[]
for z in itertools.product(range(16),repeat=3):
    ext=[set(range(4))-{a//4,a%4} for a in z]
    ix={ids[norm(tuple(x for a,c in zip(z,t) for x in (a//4,c)))]
        for t in itertools.product(*ext)} if all(len(x)==2 for x in ext) else set()
    profiles.append(sum(1<<i for i in ix))
f19=0x1c1df8efc771fff703f3
print("order-19 orientations: (contained nonbare core indices, bare plus extra)",
      [([j+1 for j,m in enumerate(q) if f19&m==m], bool(f19&bare==bare and f19&~bare)) for q in need],flush=True)

src=r'''
#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;using L=uint64_t;using M=unsigned __int128;using G=array<U,20>;using Sig=array<L,20>;
int n;
U bit(int i){return U(1)<<i;}int ct(U x){return __builtin_ctz(x);}int pop(U x){return __builtin_popcount(x);}
void edge(G&g,int a,int b){g[a]^=bit(b);g[b]^=bit(a);}
L mix(L x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct Rec{G g;Sig s;};vector<Rec>cat[20];unordered_map<L,vector<int>>buckets;
L finger(const G&g,Sig&s){for(int i=0;i<n;i++){U seen=bit(i),fr=seen;L x=1;while(fr){U f=fr,t=0;int internal=0;while(f){U a=g[ct(f)];f&=f-1;t|=a;internal+=pop(a&fr);}x=(x*23+pop(fr))*31+internal;t&=~seen;seen|=t;fr=t;}s[i]=mix(x);}
 Sig orig=s;L h=0;for(int i=0;i<n;i++){L z=0;U a=g[i];while(a){z+=orig[ct(a)];a&=a-1;}s[i]=mix(orig[i]*12582917+z);h+=s[i];}return h;}
bool iso(const G&a,const Sig&sa,const Rec&b){U dom[20]={};int ord[20],mp[20];for(int i=0;i<n;i++){for(int j=0;j<n;j++)if(sa[i]==b.s[j])dom[i]|=bit(j);if(!dom[i])return false;}
 U used=0;for(int k=0;k<n;k++){int best=-1,score=-1000;for(int i=0;i<n;i++)if(!(used&bit(i))){int z=32*pop(used&a[i])-pop(dom[i]);if(z>score)score=z,best=i;}ord[k]=best;used|=bit(best);}
 auto rec=[&](auto&&self,int k,U assigned,U targets)->bool{if(k==n)return true;int v=ord[k];U d=dom[v]&~targets,t=a[v]&assigned;
 while(t){d&=b.g[mp[ct(t)]];t&=t-1;}while(d){int j=ct(d);d&=d-1;mp[v]=j;if(self(self,k+1,assigned|bit(v),targets|bit(j)))return true;}return false;};return rec(rec,0,0,0);}
void add(const G&g){Sig s{};auto h=finger(g,s);auto&v=buckets[h];for(int i:v)if(iso(g,s,cat[n][i]))return;v.push_back(cat[n].size());cat[n].push_back({g,s});}
void gen(){buckets.clear();if(n==4){G g{};g[0]=14;g[1]=13;g[2]=11;g[3]=7;add(g);}
 for(int k:{2,4,6})if(n-k>=4)for(auto&r:cat[n-k]){auto&g=r.g;int x=n-k;vector<pair<int,int>>es;for(int i=0;i<x;i++){U t=g[i]&~(bit(i+1)-1);while(t){es.emplace_back(i,ct(t));t&=t-1;}}
 if(k==2)for(int u=0;u<x;u++){G a=g;U t=g[u]&(g[u]-1);int v=ct(t),w=ct(t&(t-1));edge(a,u,v);edge(a,x,v);edge(a,u,w);edge(a,x+1,w);edge(a,u,x);edge(a,u,x+1);edge(a,x,x+1);add(a);}
 for(int i=0;i<int(es.size());i++){auto [u,v]=es[i];G a=g;edge(a,u,v);edge(a,u,x);if(k==2){edge(a,v,x);for(int j=0;j<i;j++){auto [s,t]=es[j];G b=a;edge(b,s,t);edge(b,s,x+1);edge(b,t,x+1);edge(b,x,x+1);add(b);}}
 if(k==4){edge(a,v,x+1);for(int j=1;j<4;j++)for(int h=0;h<j;h++)if(j+h!=1)edge(a,x+j,x+h);add(a);}
 if(k==6){edge(a,v,x);edge(a,x,x+1);edge(a,x+1,x+2);edge(a,x+1,x+3);for(int j=2;j<6;j++)for(int h=2;h<j;h++)if(j+h!=5)edge(a,x+j,x+h);add(a);}
 }}}
M get(istream&f){string s;f>>s;if(!f)abort();M a=0;for(char c:s)a=16*a+(c<='9'?c-'0':10+c-'a');return a;}
M bare,need[6][6],profile_[4096];
struct Check{int N,p[3],na[3],nb[3],ord[20],col[20],nl[20],x[20][4],y[20][4];U pre[20];M seen;int remaining;
 bool dfs(int depth,int k,bool unbounded){
 if(depth==N){if(unbounded)return true;int z=0;for(int i=0;i<3;i++){int a=col[na[i]],b=col[nb[i]],c=col[p[i]];z=16*z+4*c+(a==b?a:a^b^c);}
 M t=seen|profile_[z];if(t==seen)return false;seen=t;
 if((t&bare)==bare&&(t&~bare))return true;
 for(int q=0;q<6;q++)if(remaining&bit(q))for(M m:need[q])if((t&m)==m){remaining^=bit(q);break;}
 return !remaining;}
 int v=ord[depth];U a=bit(min(k+1,unbounded?N:4))-1,t=pre[v];while(t){a&=~bit(col[ct(t)]);t&=t-1;}
 for(int j=0;j<nl[v];j++){int s=col[x[v][j]],t=col[y[v][j]];if(s==t)a&=~bit(s);else a&=bit(s)|bit(t);}
 while(a){int c=ct(a);a&=a-1;col[v]=c;if(dfs(depth+1,max(k,c+1),unbounded))return true;}return false;}
 int test(const G&h,int d){
 N=n-1;G g{};auto ix=[&](int i){return i-(i>d);};U t=h[d];for(int i=0;i<3;i++){p[i]=ix(ct(t));t&=t-1;}
 for(int v=0;v<n;v++)if(v!=d){U t=h[v]&~bit(d);while(t){g[ix(v)]|=bit(ix(ct(t)));t&=t-1;}}
 U reach=1,fr=1;while(fr){U t=0;while(fr){t|=g[ct(fr)];fr&=fr-1;}fr=t&~reach;reach|=fr;}if(reach!=bit(N)-1)return 0;
 for(int i=0;i<3;i++){U t=g[p[i]];na[i]=ct(t);nb[i]=ct(t&(t-1));}
 U used=0;for(int i=0;i<N;i++){int v=-1,score=-1000;for(int j=0;j<N;j++)if(!(used&bit(j))){int s=10*pop(used&g[j])+pop(g[j]);U t=g[j];while(t){U q=g[ct(t)];t&=t-1;if(pop(q)==3){int z=pop(q&used);s+=z==2?35:z==1?7:0;}}if(s>score)score=s,v=j;}
 ord[i]=v;pre[v]=used&g[v];nl[v]=0;U t=g[v];while(t){U q=g[ct(t)];t&=t-1;if(pop(q)==3&&pop(q&used)==2){U m=q&used;int k=nl[v]++;x[v][k]=ct(m);y[v][k]=ct(m&(m-1));}}used|=bit(v);}
 remaining=63;seen=0;if(dfs(0,0,false))return 2;if(seen||dfs(0,0,true))return 3;return 1;}
};
int main(){ifstream f("tables");bare=get(f);for(auto&q:need)for(auto&m:q)m=get(f);for(auto&m:profile_)m=get(f);
 int expected[]={1,2,5,19,85,509,4060,41301};long c[4]={};for(n=4;n<=18;n+=2){gen();if(cat[n].size()!=expected[(n-4)/2])abort();long a[4]={};Check e;
 for(auto&r:cat[n])for(int d=0;d<n;d++)a[e.test(r.g,d)]++;for(int i=0;i<4;i++)c[i]+=a[i];cout<<"parent "<<n<<" roots";for(long x:a)cout<<" "<<x;cout<<endl;}
 cout<<"total roots disconnected/free-empty/all-six-covered/unresolved";for(long x:c)cout<<" "<<x;cout<<endl;
 cout<<"port-ordered connected seed deletions: empty "<<6*c[1]<<" sufficient "<<6*c[2]<<" unresolved "<<6*c[3]<<endl;}
'''
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d);(p/"s.cpp").write_text(src)
    (p/"tables").write_text("\n".join(format(m,"x") for m in [bare]+sum(need,[])+profiles))
    subprocess.run(["g++","-O3","-std=c++17","s.cpp","-o","run"],cwd=p,check=True)
    subprocess.run(["./run"],cwd=p,check=True,timeout=140)
print("compressed choices by number of nonbare cores",
      [comb(14,k)*6**k for k in range(15)],"sum",7**14)
print("labelled nontrivial catalogue choices if counting distinct oriented relation pairs",1894**14-1)
```
