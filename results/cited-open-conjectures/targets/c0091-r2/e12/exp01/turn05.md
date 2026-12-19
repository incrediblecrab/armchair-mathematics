```python
from pathlib import Path
import tempfile, subprocess, time, base64, zlib
src = r'''
#include <bits/stdc++.h>
using namespace std;
using I=uint32_t;using L=uint64_t;using B=__uint128_t;
int pop(I x){return __builtin_popcount(x);}int low(I x){return __builtin_ctz(x);}
struct G{I a[18]{};};
void edge(G&g,int a,int b){g.a[a]^=1u<<b;g.a[b]^=1u<<a;}
int n;
L mixh(L x){x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return x^(x>>31);}
struct Entry{G g;array<L,18> c;};vector<Entry> out;unordered_map<L,vector<int>> buckets;
bool iso(const G&a,const G&b,I used,I todo,const I*c){
 if(!todo)return true;int x=-1,k=1000;
 for(I t=todo;t;t&=t-1){int i=low(t),s=pop(c[i]&~used);if(!s)return false;int f=8*s+pop(a.a[i]&todo);if(f<k)k=f,x=i;}
 todo^=1u<<x;for(I s=c[x]&~used;s;s&=s-1){int y=low(s);I cc[18];
 for(I t=todo;t;t&=t-1){int i=low(t);cc[i]=c[i]&((a.a[i]&(1u<<x))?b.a[y]:~b.a[y]);}
 if(iso(a,b,used|(1u<<y),todo,cc))return true;}return false;
}
void add(const G&g){array<L,18>c{},z{};
 for(int i=0;i<n;++i){I layer=1u<<i,seen=layer;L h=1;
 while(layer){I nx=0;int e=0;for(I t=layer;t;t&=t-1){I a=g.a[low(t)];nx|=a;e+=pop(a&layer);}
 h=h*269+7*pop(layer)+e;layer=nx&~seen;seen|=layer;}c[i]=mixh(h);}
 for(int k=0;k<2;k++){for(int i=0;i<n;i++){L v=0;for(I t=g.a[i];t;t&=t-1)v+=c[low(t)];z[i]=mixh(v+17*c[i]);}swap(c,z);}
 L h=accumulate(c.begin(),c.begin()+n,L(0));auto&list=buckets[h];
 for(auto j:list){auto&e=out[j];I cc[18]{};for(int i=0;i<n;i++)for(int k=0;k<n;k++)if(c[i]==e.c[k])cc[i]|=1u<<k;
 if(iso(g,e.g,0,(1u<<n)-1,cc))return;}list.push_back(out.size());out.push_back({g,c});}
vector<G> graphs[19];
void gen(){out.clear();buckets.clear();if(n==4){G g;for(int i=0;i<4;i++)for(int j=0;j<i;j++)edge(g,i,j);add(g);}
 for(int del:{2,4,6})if(n-del>=4)for(auto&h:graphs[n-del]){int a=n-del;vector<pair<int,int>>E;
 for(int i=0;i<a;i++)for(I s=h.a[i]&((1u<<i)-1);s;s&=s-1)E.emplace_back(i,low(s));
 if(del==2){for(int v=0;v<a;v++){I t=h.a[v];int p=low(t);t&=t-1;int q=low(t);G g=h;
 edge(g,v,p);edge(g,v,q);edge(g,p,a);edge(g,q,a+1);edge(g,v,a);edge(g,v,a+1);edge(g,a,a+1);add(g);}
 for(int i=0;i<(int)E.size();i++)for(int j=0;j<i;j++){auto[p,q]=E[i];auto[r,s]=E[j];G g=h;edge(g,p,q);edge(g,r,s);edge(g,p,a);edge(g,q,a);edge(g,r,a+1);edge(g,s,a+1);edge(g,a,a+1);add(g);}
 }else for(auto[p,q]:E){G g=h;edge(g,p,q);edge(g,a,a+2);edge(g,a,a+3);edge(g,a+1,a+2);edge(g,a+1,a+3);edge(g,a+2,a+3);
 if(del==4){edge(g,p,a);edge(g,q,a+1);}else{edge(g,a,a+4);edge(g,a+1,a+4);edge(g,a+4,a+5);edge(g,a+5,p);edge(g,a+5,q);}add(g);}}
 for(auto&e:out)graphs[n].push_back(e.g);}
int norm(const int*s,int len,int base){int m[24],k=0,v=0;fill(m,m+24,-1);for(int i=0;i<len;i++){if(m[s[i]]<0)m[s[i]]=k++;v=v*base+m[s[i]];}return v;}
vector<array<int,6>> words;int ind[46656],perms[6][87];
void init(){array<int,6>s{};for(int i=0;i<46656;i++){int j=i;for(int t=5;t>=0;t--){s[t]=j%6;j/=6;}
 if(s[0]==s[1]||s[2]==s[3]||s[4]==s[5]||norm(s.data(),6,6)!=i)continue;ind[i]=words.size();words.push_back(s);}assert(words.size()==87);
 array<int,3>p{0,1,2};int pi=0;do{for(int i=0;i<87;i++){int v[6];for(int j=0;j<3;j++)for(int k=0;k<2;k++)v[2*j+k]=words[i][2*p[j]+k];perms[pi][i]=ind[norm(v,6,6)];}pi++;}while(next_permutation(p.begin(),p.end()));}
struct Rel{B f=0,u=0;bool operator<(const Rel&o)const{return f!=o.f?f<o.f:u<o.u;}};
Rel perm(Rel a,int p){Rel b;for(int i=0;i<87;i++){if((a.f>>i)&1)b.f|=B(1)<<perms[p][i];if((a.u>>i)&1)b.u|=B(1)<<perms[p][i];}return b;}
unordered_map<int,Rel> memo;
Rel local(int key){auto it=memo.find(key);if(it!=memo.end())return it->second;
 int a[9];for(int i=8,j=key;i>=0;i--){a[i]=j%9;j/=9;}int k=*max_element(a,a+9)+1;int opts[3][16],sz[3]{};
 for(int i=0;i<3;i++){int p=a[3*i],x=a[3*i+1],y=a[3*i+2];for(int c=0;c<k+3;c++)
 if(c!=p&&(x==y?c!=x:(c==x||c==y)))opts[i][sz[i]++]=c;}
 Rel r;for(int i=0;i<sz[0];i++)for(int j=0;j<sz[1];j++)for(int l=0;l<sz[2];l++){
 int w[]={a[0],opts[0][i],a[3],opts[1][j],a[6],opts[2][l]};B bit=B(1)<<ind[norm(w,6,6)];
 r.u|=bit;if(k<=4&&w[1]<4&&w[3]<4&&w[5]<4)r.f|=bit;}return memo[key]=r;}
struct Search{
 int order[18],col[18],adj[18][3],ac[18]{},checks[18][3][2],bc[18]{},raw[9],last[18];Rel res;
 void rec(int t,I active,bool four){
 if(t==n-1){int a[9];for(int j=0;j<9;j++)a[j]=col[raw[j]];
 auto r=local(norm(a,9,9));res.u|=r.u;if(four)res.f|=r.f;return;}
 int v=order[t];I allow=active|((~active)&(active+1));
 for(int i=0;i<ac[t];i++)allow&=~(1u<<col[adj[t][i]]);
 for(int i=0;i<bc[t];i++){int x=col[checks[t][i][0]],y=col[checks[t][i][1]];allow&=(x==y?~(1u<<x):((1u<<x)|(1u<<y)));}
 I keep=active;
 if(last[t]){keep=0;for(int j=0;j<t;j++)if(last[order[j]+18]>t)keep|=1u<<col[order[j]];}
 for(;allow;allow&=allow-1){int a=low(allow);col[v]=a;rec(t+1,keep|((last[v+18]>t)?(1u<<a):0u),four&&a<4);}
 }
 bool run(G g,int v){int pi=0;for(I t=g.a[v];t;t&=t-1){int p=low(t);g.a[p]^=1u<<v;I s=g.a[p];raw[pi++]=p;raw[pi++]=low(s);s&=s-1;raw[pi++]=low(s);}
 g.a[v]=0;I todo=((1u<<n)-1)^(1u<<v),done=0;
 for(int t=0;t<n-1;t++){int best=-1,w=-1;for(I s=todo;s;s&=s-1){int x=low(s),prior=pop(g.a[x]&done);if(t&&!prior)continue;
 int score=10*prior;for(I b=g.a[x];b;b&=b-1){I a=g.a[low(b)];if(pop(a)==3)score+=pop(a&done)==2?22:pop(a&done);}if(score>best)best=score,w=x;}
 if(w<0)return false;order[t]=w;for(I b=g.a[w]&done;b;b&=b-1)adj[t][ac[t]++]=low(b);
 for(I b=g.a[w];b;b&=b-1){I a=g.a[low(b)],s=a&done;if(pop(a)==3&&pop(s)==2){int*i=checks[t][bc[t]++];i[0]=low(s);s&=s-1;i[1]=low(s);}}
 todo^=1u<<w;done|=1u<<w;}
 fill(last,last+36,0);
 for(int t=0;t<n-1;t++){last[order[t]+18]=max(last[order[t]+18],t);
 for(int j=0;j<ac[t];j++)last[adj[t][j]+18]=t;
 for(int j=0;j<bc[t];j++)for(int k=0;k<2;k++)last[checks[t][j][k]+18]=t;}
 for(int j:raw)last[j+18]=n-1;
 for(int t=0;t<n-1;t++)if(last[order[t]+18]>t&&last[order[t]+18]<n-1)last[last[order[t]+18]]=1;
 rec(0,0,true);return true;}
};
string hx(B x){char s[48];sprintf(s,"%016llx%016llx",(unsigned long long)(x>>64),(unsigned long long)x);return s;}
string graph6(G g){string s(1,char(63+n));int bits=0,v=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){v=2*v+((g.a[i]>>j)&1);if(++bits==6){s+=char(63+v);bits=v=0;}}if(bits)s+=char(63+(v<<(6-bits)));return s;}
int main(int argc,char**argv){
 init();set<Rel> reps;int expect[]={1,2,5,19,85,509,4060,41301};int known[]={1,3,13,68,198,362,438,457};
 for(n=4;n<=18;n+=2){
 gen();assert(graphs[n].size()==expect[(n-4)/2]);vector<int> idx(graphs[n].size());iota(idx.begin(),idx.end(),0);
 if(n==18){mt19937 rng(401);shuffle(idx.begin(),idx.end(),rng);}
 int i=0;for(int ix:idx){i++;if(n==18&&(i<=atoi(argv[1])||i>atoi(argv[2])))continue;
 G h=graphs[n][ix];for(int v=0;v<n;v++){Search s;if(!s.run(h,v))continue;Rel r=s.res;int bp=0;
 for(int p=1;p<6;p++){auto z=perm(s.res,p);if(z<r)r=z,bp=p;}
 if(reps.insert(r).second&&n==18)cout<<"DELTA "<<i<<" "<<hx(r.f)<<" "<<hx(r.u)<<" "<<graph6(h)<<" "<<v<<" "<<bp<<endl;}
 if(n==18&&i%2000==0)cout<<"progress "<<i<<" "<<reps.size()<<endl;
 if(n==18&&reps.size()==457)break;}
 cout<<"summary "<<n<<" "<<reps.size()<<endl;if(n<18)assert(reps.size()==known[(n-4)/2]);}
}
'''.replace("raw[9],last[18]", "raw[9],last[36]")
with tempfile.TemporaryDirectory(prefix="q41theta-") as work:
    d=Path(work)
    (d/"a.cc").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-march=native","a.cc","-o","a"],cwd=d,check=True)
    try:
        subprocess.run(["./a","0","41301"],cwd=d,check=True,timeout=277)
    except subprocess.TimeoutExpired:
        print("batch timed out; completed range and new pairs above")
print("portable generator",base64.b85encode(zlib.compress(src.encode(),9)).decode())
```
