```python
import itertools, subprocess, tempfile
from pathlib import Path

def norm(t):
    d = {x:i for i,x in enumerate(dict.fromkeys(t))}
    return tuple(d[x] for x in t)

states = sorted({norm(t) for t in itertools.product(range(6), repeat=6)
                 if all(t[i] != t[i+1] for i in (0,2,4))})
ids = {t:i for i,t in enumerate(states)}
cores = [int(x,16) for x in
         "182 300180603000000 14000000000064040 18003000000000000000 180160000000000000 800180800000 20050010210c30".split()]
assert len(states)==87

# Directly certify the sufficient property without assuming the 55 minima,
# a stored catalogue, or that four-empty shores are unrestrictedly empty.
# For four colours a fixed interior colouring gives exactly two choices
# at each exterior vertex. If the two internal neighbours have colours a,b,
# forbid a when a=b; otherwise permit exactly a and b. Also forbid the port
# colour. Thus each local response is indexed by (port, second forbidden).
profile=[]
for z in itertools.product(range(16),repeat=3):
    ext=[set(range(4))-{j//4,j%4} for j in z]
    if any(len(x)!=2 for x in ext):
        profile.append(0);continue
    ix={ids[norm(tuple(x for j,c in zip(z,t) for x in (j//4,c)))]
        for t in itertools.product(*ext)}
    profile.append(sum(1<<j for j in ix))

src=r'''
#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;using L=uint64_t;using Big=unsigned __int128;
using G=array<U,20>;using Sig=array<L,20>;
int n;
U bit(int i){return U(1)<<i;}int ct(U u){return __builtin_ctz(u);}int pop(U u){return __builtin_popcount(u);}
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
Big get(istream&f){string s;f>>s;if(!f)abort();Big a=0;for(char c:s)a=16*a+(c<='9'?c-'0':10+c-'a');return a;}
Big cores[7],profiles[4096];
struct Check{int N,p[3],na[3],nb[3],ord[20],col[20],nl[20],x[20][4],y[20][4];U pre[20];Big seen;
 int test(const G&h,int d){
 N=n-1;G g{};auto num=[&](int i){return i-(i>d);};U t=h[d];for(int i=0;i<3;i++){p[i]=num(ct(t));t&=t-1;}
 for(int v=0;v<n;v++)if(v!=d){U t=h[v]&~bit(d);while(t){g[num(v)]|=bit(num(ct(t)));t&=t-1;}}
 U reach=1,fr=1;while(fr){U t=0;while(fr){t|=g[ct(fr)];fr&=fr-1;}fr=t&~reach;reach|=fr;}if(reach!=bit(N)-1)return 0;
 for(int i=0;i<3;i++){U a=g[p[i]];na[i]=ct(a);nb[i]=ct(a&(a-1));}
 U used=0;for(int i=0;i<N;i++){int v=-1,score=-1000;for(int j=0;j<N;j++)if(!(used&bit(j))){int s=10*pop(used&g[j])+pop(g[j]);U t=g[j];while(t){U q=g[ct(t)];t&=t-1;if(pop(q)==3){int z=pop(q&used);s+=z==2?35:z==1?7:0;}}if(s>score)score=s,v=j;}
 ord[i]=v;pre[v]=used&g[v];nl[v]=0;U t=g[v];while(t){U q=g[ct(t)];t&=t-1;if(pop(q)==3&&pop(q&used)==2){U m=q&used;int k=nl[v]++;x[v][k]=ct(m);y[v][k]=ct(m&(m-1));}}used|=bit(v);}
 seen=0;int res=dfs(0,0,4);if(res)return res;if(seen)return 4;
 // For unrestricted colours every proper internal colouring satisfying
 // all degree-three stars extends at the three degree-two ports. Exterior
 // vertices are independent, and fresh colours are available if needed.
 return dfs(0,0,N+1)?5:1;
 }
 int dfs(int i,int K,int limit){if(i==N){if(limit!=4)return 1;int z=0;for(int j=0;j<3;j++){int a=col[na[j]],b=col[nb[j]],p0=col[p[j]];int missing=a==b?a:(p0^a^b);z=16*z+4*p0+missing;}
 Big t=seen|profiles[z];if(t!=seen){seen=t;for(int j=1;j<7;j++)if((t&cores[j])==cores[j])return 2;
 if((t&cores[0])==cores[0]&&(t&~cores[0]))return 3;}return 0;}
 int v=ord[i];U a=bit(min(K+1,limit))-1,t=pre[v];while(t){a&=~bit(col[ct(t)]);t&=t-1;}for(int h=0;h<nl[v];h++){int s=col[x[v][h]],t=col[y[v][h]];if(s==t)a&=~bit(s);else a&=bit(s)|bit(t);}
 while(a){int c=ct(a);a&=a-1;col[v]=c;int r=dfs(i+1,max(K,c+1),limit);if(r)return r;}return 0;}
};
int main(){ifstream f("tables");for(auto&c:cores)c=get(f);for(auto&c:profiles)c=get(f);
 int expected[]={1,2,5,19,85,509,4060,41301};long counts[6]={};
 for(n=4;n<=18;n+=2){gen();if(cat[n].size()!=expected[(n-4)/2])abort();long out[6]={};Check e;
 for(auto&r:cat[n])for(int d=0;d<n;d++){int z=e.test(r.g,d);out[z]++;counts[z]++;}
 cout<<"parent order "<<n<<" parents "<<cat[n].size()<<" rooted classifications";for(auto c:out)cout<<" "<<c;cout<<endl;}
 cout<<"totals";for(auto c:counts)cout<<" "<<c;cout<<endl;}
'''
# With a parent of order four N+1 equals four; the unrestricted branch
# must use a distinct sentinel even for this small edge case.
src=src.replace("dfs(0,0,N+1)?5:1","dfs(0,0,24)?5:1")
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d)
    (p/"s.cpp").write_text(src)
    (p/"tables").write_text("\n".join(format(m,"x") for m in cores+profile))
    subprocess.run(["g++","-O3","-std=c++17","s.cpp","-o","run"],cwd=p,check=True)
    print("columns: disconnected / unrestrictedly empty / contains nonbare core / contains bare plus extra / nonempty insufficient / four-empty but unrestricted SAT",flush=True)
    subprocess.run(["./run"],cwd=p,check=True,timeout=170)
```


