```python
import itertools, subprocess, tempfile, time
from pathlib import Path

H = "300180603000000 1400a00300306d9eb 38e1c701f8f00000 14000a02d5035231c30 1dc03e01e87c05000000 181438e0c300d8f66c7c 1c1c38e18501b007dbf3 c18170afb57bb7a00382 1c1c30e1c70178f7f46c 1dc17d0bd85bc007dc78 c0dd45ee383a3f06d868 1dc1bb6df377def00000 d55dfdefe861fec00000 1c1df8efc0703f0703f3 1dc1f80ff871c7c71c70 c1ddc6cc3f7e1d37ec5c dd9df8edb75bf0a7fdf3 ddd5fdaff87bf7c61be3"
def canon(t):
    m={c:i for i,c in enumerate(dict.fromkeys(t))}
    return tuple(m[c] for c in t)
states=sorted({canon(t) for t in itertools.product(range(6),repeat=6) if all(t[i]!=t[i+1] for i in (0,2,4))})
ids={t:i for i,t in enumerate(states)}
pm=[[ids[canon([a for j in p for a in t[2*j:2*j+2]])] for t in states] for p in itertools.permutations(range(3))]
mins=sorted({sum(1<<j for i,j in enumerate(p) if m>>i&1) for m in (int(x,16) for x in H.split()) for p in pm},key=lambda m:(m.bit_count(),m))
assert len(mins)==55
src=r'''
#include <bits/stdc++.h>
using namespace std;using U=uint32_t;using L=uint64_t;using Big=unsigned __int128;
using G=array<U,20>;using A=array<int,20>;using Sig=array<L,20>;
int B(int v){return 1<<v;}int ct(U x){return __builtin_ctz(x);}int pop(U x){return __builtin_popcount(x);}
void edge(G&g,int a,int b){g[a]^=B(b);g[b]^=B(a);}
string g6(const G&g,int n){string s(1,char(63+n));int m=0,k=0;for(int i=1;i<n;i++)for(int j=0;j<i;j++){m=2*m+!!(g[i]&B(j));if(++k==6){s+=char(m+63);m=k=0;}}if(k)s+=char(63+(m<<(6-k)));return s;}
string hexs(Big x){if(!x)return "0";string s;while(x){s+="0123456789abcdef"[int(x&15)];x>>=4;}reverse(s.begin(),s.end());return s;}
L hash64(L x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct Rec{G g;Sig s;};
vector<Rec>cat[20];unordered_map<L,vector<int>> buckets;
int n;
L fingerprint(const G&g,Sig&s){
 for(int i=0;i<n;i++){U seen=B(i),fr=seen;L x=1;while(fr){U f=fr,t=0;int internal=0;while(f){U a=g[ct(f)];f&=f-1;t|=a;internal+=pop(a&fr);}x=(x*23+pop(fr))*31+internal;t&=~seen;seen|=t;fr=t;}s[i]=hash64(x);}
 Sig orig=s;L h=0;for(int i=0;i<n;i++){L z=0;U a=g[i];while(a){z+=orig[ct(a)];a&=a-1;}s[i]=hash64(orig[i]*12582917+z);h+=s[i];}return h;
}
bool iso(const G&a,const Sig&sa,const Rec&b){
 U dom[20]={};int ord[20],mp[20];for(int i=0;i<n;i++){for(int j=0;j<n;j++)if(sa[i]==b.s[j])dom[i]|=B(j);if(!dom[i])return false;}
 U used=0;for(int k=0;k<n;k++){int best=-1,score=-1000;for(int i=0;i<n;i++)if(!(used&B(i))){int z=32*pop(used&a[i])-pop(dom[i]);if(z>score)score=z,best=i;}ord[k]=best;used|=B(best);}
 auto rec=[&](auto&&self,int k,U assigned,U targets)->bool{if(k==n)return true;int v=ord[k];U d=dom[v]&~targets,t=a[v]&assigned;
 while(t){d&=b.g[mp[ct(t)]];t&=t-1;}while(d){int j=ct(d);d&=d-1;mp[v]=j;if(self(self,k+1,assigned|B(v),targets|B(j)))return true;}return false;};
 return rec(rec,0,0,0);
}
void add(const G&g){Sig s{};auto h=fingerprint(g,s);auto&v=buckets[h];for(int i:v)if(iso(g,s,cat[n][i]))return;v.push_back(cat[n].size());cat[n].push_back({g,s});}
void gen(){
 buckets.clear();if(n==4){G g{};g[0]=14;g[1]=13;g[2]=11;g[3]=7;add(g);}
 for(int k:{2,4,6})if(n-k>=4)for(auto&r:cat[n-k]){auto&g=r.g;int x=n-k;vector<pair<int,int>>es;for(int i=0;i<x;i++){U t=g[i]&~(B(i+1)-1);while(t){es.emplace_back(i,ct(t));t&=t-1;}}
 if(k==2)for(int u=0;u<x;u++){G a=g;U t=g[u]&(g[u]-1);int v=ct(t),w=ct(t&(t-1));edge(a,u,v);edge(a,x,v);edge(a,u,w);edge(a,x+1,w);edge(a,u,x);edge(a,u,x+1);edge(a,x,x+1);add(a);}
 for(int i=0;i<int(es.size());i++){auto [u,v]=es[i];G a=g;edge(a,u,v);edge(a,u,x);if(k==2){edge(a,v,x);for(int j=0;j<i;j++){auto [s,t]=es[j];G b=a;edge(b,s,t);edge(b,s,x+1);edge(b,t,x+1);edge(b,x,x+1);add(b);}}
 if(k==4){edge(a,v,x+1);for(int j=1;j<4;j++)for(int h=0;h<j;h++)if(j+h!=1)edge(a,x+j,x+h);add(a);}
 if(k==6){edge(a,v,x);edge(a,x,x+1);edge(a,x+1,x+2);edge(a,x+1,x+3);for(int j=2;j<6;j++)for(int h=2;h<j;h++)if(j+h!=5)edge(a,x+j,x+h);add(a);}
 }}}
int pm[6][87],lut[4096];Big prof[16][16][16];vector<Big> known;
Big rot(Big m,int p){Big r=0;for(int i=0;i<87;i++)if((m>>i)&1)r|=Big(1)<<pm[p][i];return r;}
string norm(string s){int tab[8]={},k=0;for(char&x:s){int c=x-'0';if(!tab[c])tab[c]=++k;x='0'+tab[c]-1;}return s;}
void init(){map<string,int>d;ifstream f("input");string s;for(int i=0;i<87;i++){f>>s;d[s]=i;}for(auto&r:pm)for(auto&j:r)f>>j;while(f>>s){Big m=0;for(char c:s)m=16*m+(c<='9'?c-'0':10+c-'a');known.push_back(m);}
 for(int i=0;i<4096;i++){s="000000";int j=i;for(int q=5;q>=0;q--){s[q]+=j%4;j/=4;}auto it=d.find(norm(s));lut[i]=it==d.end()?-1:it->second;}
 for(int i=0;i<16;i++)for(int j=0;j<16;j++)for(int k=0;k<16;k++){if(i/4==i%4||j/4==j%4||k/4==k%4)continue;for(int a=0;a<4;a++)if(a!=i/4&&a!=i%4)for(int b=0;b<4;b++)if(b!=j/4&&b!=j%4)for(int c=0;c<4;c++)if(c!=k/4&&c!=k%4){
 int t=((i/4*4+a)*16+(j/4*4+b))*16+(k/4*4+c);prof[i][j][k]|=Big(1)<<lut[t];}}
}
struct Enum{G g;int orig,ord[20],pre[20],col[20],port[3],na[3],nb[3],nl[20],x[20][4],y[20][4];Big mask;
bool dfs(int i,int K){
 if(i==orig){int z[3];for(int j=0;j<3;j++){int a=col[na[j]],b=col[nb[j]],p=col[port[j]];int missing=a==b?a:(p^a^b);z[j]=4*p+missing;}
 Big t=mask|prof[z[0]][z[1]][z[2]];if(t!=mask){mask=t;for(Big m:known)if((t&m)==m)return true;}return false;}
 int v=ord[i],a=B(min(4,K+1))-1;U p=pre[v];while(p){a&=~B(col[ct(p)]);p&=p-1;}for(int h=0;h<nl[v];h++){int s=col[x[v][h]],t=col[y[v][h]];if(s==t)a&=~B(s);else a&=B(s)|B(t);}
 while(a){int c=ct(a);a&=a-1;col[v]=c;if(dfs(i+1,max(K,c+1)))return true;}return false;}
int shore(const G&h,int d){
 orig=n-1;g.fill(0);auto num=[&](int v){return v-(v>d);};U ps=h[d];for(int i=0;i<3;i++){port[i]=num(ct(ps));ps&=ps-1;}
 for(int v=0;v<n;v++)if(v!=d){U a=h[v]&~B(d);while(a){g[num(v)]|=B(num(ct(a)));a&=a-1;}}
 U reach=1,fr=1;while(fr){U t=0;while(fr){t|=g[ct(fr)];fr&=fr-1;}fr=t&~reach;reach|=fr;}if(reach!=U(B(orig)-1))return -1;
 for(int i=0;i<3;i++){U t=g[port[i]];na[i]=ct(t);nb[i]=ct(t&(t-1));}
 U used=0;for(int i=0;i<orig;i++){int v=-1,score=-1000;for(int j=0;j<orig;j++)if(!(used&B(j))){int s=10*pop(used&g[j])+pop(g[j]);U t=g[j];while(t){U q=g[ct(t)];t&=t-1;if(pop(q)==3){int z=pop(q&used);s+=z==2?35:z==1?7:0;}}if(s>score)score=s,v=j;}
 ord[i]=v;pre[v]=used&g[v];nl[v]=0;U t=g[v];while(t){U q=g[ct(t)];t&=t-1;if(pop(q)==3&&pop(q&used)==2){U m=q&used;int k=nl[v]++;x[v][k]=ct(m);y[v][k]=ct(m&(m-1));}}used|=B(v);}
 mask=0;return dfs(0,0)?1:mask?2:0;}
};
int main(int argc,char**argv){init();auto start=chrono::steady_clock::now();auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};int expect[]={1,2,5,19,85,509,4060,41301};for(n=4;n<=18;n+=2){gen();cout<<"parents "<<n<<" "<<cat[n].size()<<" time "<<sec()<<endl;if(cat[n].size()!=expect[(n-4)/2])abort();}
 n=18;Enum e;int counts[4]={};int lo=atoi(argv[1]),hi=atoi(argv[2]);for(int i=lo;i<hi;i++){for(int d=0;d<n;d++){int t=e.shore(cat[n][i].g,d);counts[t+1]++;if(t==2){Big m=e.mask;cout<<"NEW "<<i<<" "<<d<<" "<<g6(cat[n][i].g,n)<<" "<<hexs(m)<<endl;
 for(int p=0;p<6;p++){auto v=rot(m,p);if(find(known.begin(),known.end(),v)==known.end())known.push_back(v);}}}
 if((i+1)%2000==0||i+1==hi)cout<<"prefix "<<i+1<<" disconnected/empty/covered/new "<<counts[0]<<" "<<counts[1]<<" "<<counts[2]<<" "<<counts[3]<<" seconds "<<sec()<<endl;}
 sort(known.begin(),known.end());known.erase(unique(known.begin(),known.end()),known.end());int nm=0,norbit=0;for(Big a:known){bool ok=true;for(Big b:known)if(a!=b&&(a&b)==b)ok=false;if(ok){nm++;bool rep=true;for(int p=0;p<6;p++)if(rot(a,p)<a)rep=false;if(rep){norbit++;cout<<"MIN "<<hexs(a)<<"\n";}}}cout<<"totals "<<nm<<" "<<norbit<<endl;}
'''
with tempfile.TemporaryDirectory(dir=".") as d:
    w=Path(d);(w/"s.cpp").write_text(src)
    (w/"input").write_text("\n".join(["".join(map(str,t)) for t in states]+[" ".join(map(str,p)) for p in pm]+[format(m,"x") for m in mins]))
    subprocess.run(["g++","-std=c++17","-O3","s.cpp","-o","run"],cwd=w,check=True)
    try:subprocess.run(["./run","0","41301"],cwd=w,timeout=277,check=True)
    except subprocess.TimeoutExpired: print("Time cap; only completed prefixes above are certified.")
````
