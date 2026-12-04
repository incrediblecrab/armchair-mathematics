```python
from pathlib import Path
import subprocess, tempfile, time, struct, zlib, base64, itertools
import networkx as nx

start = time.monotonic()
old = Path("/tmp/q41theta-jlhxl5au")
reuse = (old/"s").is_file() and (old/"s.cc").is_file()
d = old if reuse else Path(tempfile.mkdtemp(prefix="q41theta-"))
print("workdir", d, "reuse", reuse, flush=True)

if not reuse:
    src = r'''
#include <bits/stdc++.h>
using namespace std; using U=uint32_t;using H=uint64_t;using B=__uint128_t;
int n;int lo(U s){return __builtin_ctz(s);}int pc(U s){return __builtin_popcount(s);}
struct G{U a[20]{};};void ed(G&g,int i,int j){g.a[i]^=1u<<j;g.a[j]^=1u<<i;}
struct Entry{G g;array<H,20> c;};vector<Entry> out;unordered_map<H,vector<int>> buckets;
H mixh(H x){x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return x^(x>>31);}
bool iso(const G&a,const G&b,U used,U todo,const U*c){
 if(!todo)return true;int x=-1,k=1000;
 for(U t=todo;t;t&=t-1){int i=lo(t),s=pc(c[i]&~used);if(!s)return false;int f=8*s+pc(a.a[i]&todo);if(f<k)k=f,x=i;}
 todo^=1u<<x;for(U s=c[x]&~used;s;s&=s-1){int y=lo(s);U cc[20];
 for(U t=todo;t;t&=t-1){int i=lo(t);cc[i]=c[i]&((a.a[i]&(1u<<x))?b.a[y]:~b.a[y]);}
 if(iso(a,b,used|(1u<<y),todo,cc))return true;}return false;
}
void add(const G&g){array<H,20>c{},z{};
 for(int i=0;i<n;++i){U layer=1u<<i,seen=layer;H h=1;
 while(layer){U nx=0;int e=0;for(U t=layer;t;t&=t-1){U a=g.a[lo(t)];nx|=a;e+=pc(a&layer);}
 h=h*269+7*pc(layer)+e;layer=nx&~seen;seen|=layer;}c[i]=mixh(h);}
 for(int k=0;k<2;k++){for(int i=0;i<n;i++){H v=0;for(U t=g.a[i];t;t&=t-1)v+=c[lo(t)];z[i]=mixh(v+17*c[i]);}swap(c,z);}
 H h=accumulate(c.begin(),c.begin()+n,H(0));auto&list=buckets[h];
 for(auto j:list){auto&e=out[j];U cc[20]{};for(int i=0;i<n;i++)for(int k=0;k<n;k++)if(c[i]==e.c[k])cc[i]|=1u<<k;
 if(iso(g,e.g,0,(1u<<n)-1,cc))return;}list.push_back(out.size());out.push_back({g,c});}
string fn(int k){return "c"+to_string(k);}
vector<G> readg(int k){vector<G>r;if(k<4)return r;ifstream f(fn(k),ios::binary);assert(f);G g;
 while(f.read((char*)g.a,4*k))r.push_back(g);return r;}
void gen(){if(n==4){G g;for(int i=0;i<4;i++)for(int j=0;j<i;j++)ed(g,i,j);add(g);}
 for(int del:{2,4,6})for(auto&h:readg(n-del)){int a=n-del;vector<pair<int,int>>E;
 for(int i=0;i<a;i++)for(U s=h.a[i]&((1u<<i)-1);s;s&=s-1)E.emplace_back(i,lo(s));
 if(del==2){for(int v=0;v<a;v++){U t=h.a[v];int p=lo(t);t&=t-1;int q=lo(t);G g=h;
 ed(g,v,p);ed(g,v,q);ed(g,p,a);ed(g,q,a+1);ed(g,v,a);ed(g,v,a+1);ed(g,a,a+1);add(g);}
 for(int i=0;i<(int)E.size();i++)for(int j=0;j<i;j++){auto[p,q]=E[i];auto[r,s]=E[j];G g=h;ed(g,p,q);ed(g,r,s);ed(g,p,a);ed(g,q,a);ed(g,r,a+1);ed(g,s,a+1);ed(g,a,a+1);add(g);}
 }else for(auto[p,q]:E){G g=h;ed(g,p,q);ed(g,a,a+2);ed(g,a,a+3);ed(g,a+1,a+2);ed(g,a+1,a+3);ed(g,a+2,a+3);
 if(del==4){ed(g,p,a);ed(g,q,a+1);}else{ed(g,a,a+4);ed(g,a+1,a+4);ed(g,a+4,a+5);ed(g,a+5,p);ed(g,a+5,q);}add(g);}}
 ofstream f(fn(n),ios::binary);for(auto&e:out)f.write((char*)e.g.a,4*n);}
int norm(const int*s,int len,int base){int m[32],k=0,v=0;fill(m,m+32,-1);for(int i=0;i<len;i++){if(m[s[i]]<0)m[s[i]]=k++;v=v*base+m[s[i]];}return v;}
vector<array<int,6>> words;int ind[46656],perms[6][87];
void init(){array<int,6>s{};for(int i=0;i<46656;i++){int j=i;for(int t=5;t>=0;t--){s[t]=j%6;j/=6;}
 if(s[0]==s[1]||s[2]==s[3]||s[4]==s[5]||norm(s.data(),6,6)!=i)continue;ind[i]=words.size();words.push_back(s);}assert(words.size()==87);
 array<int,3>p{0,1,2};int pi=0;do{for(int i=0;i<87;i++){int v[6];for(int j=0;j<3;j++)for(int k=0;k<2;k++)v[2*j+k]=words[i][2*p[j]+k];perms[pi][i]=ind[norm(v,6,6)];}pi++;}while(next_permutation(p.begin(),p.end()));}
struct Rel{B f=0,u=0;bool operator<(const Rel&o)const{return f!=o.f?f<o.f:u<o.u;}};
unordered_map<int,Rel> memo;
Rel local(const int*raw){int key=norm(raw,9,9);auto it=memo.find(key);if(it!=memo.end())return it->second;
 int a[9];for(int i=8,j=key;i>=0;i--){a[i]=j%9;j/=9;}int k=*max_element(a,a+9)+1;int opts[3][16],sz[3]{};
 for(int i=0;i<3;i++){int p=a[3*i],x=a[3*i+1],y=a[3*i+2];for(int c=0;c<k+3;c++)
 if(c!=p&&(x==y?c!=x:(c==x||c==y)))opts[i][sz[i]++]=c;}
 Rel r;for(int i=0;i<sz[0];i++)for(int j=0;j<sz[1];j++)for(int l=0;l<sz[2];l++){
 int w[]={a[0],opts[0][i],a[3],opts[1][j],a[6],opts[2][l]};B bit=B(1)<<ind[norm(w,6,6)];
 r.u|=bit;if(k<=4&&w[1]<4&&w[3]<4&&w[5]<4)r.f|=bit;}return memo[key]=r;}
struct Search{int ports[3],inside[3][2],order[20],col[20],adj[20][3],ac[20]{},checks[20][4][2],bc[20]{};Rel res;
 void rec(int t,int used){if(t==n-1){int w[9];for(int j=0;j<3;j++){w[3*j]=col[ports[j]];w[3*j+1]=col[inside[j][0]];w[3*j+2]=col[inside[j][1]];}
 auto r=local(w);res.u|=r.u;if(used<=4)res.f|=r.f;return;}
 int v=order[t];U allow=(2u<<used)-1;for(int i=0;i<ac[t];i++)allow&=~(1u<<col[adj[t][i]]);
 for(int i=0;i<bc[t];i++){int x=col[checks[t][i][0]],y=col[checks[t][i][1]];allow&=(x==y?~(1u<<x):((1u<<x)|(1u<<y)));}
 for(;allow;allow&=allow-1){int a=lo(allow);col[v]=a;rec(t+1,max(used,a+1));}}
 bool run(G g,int v){int pi=0;for(U t=g.a[v];t;t&=t-1){int p=lo(t);ports[pi]=p;g.a[p]^=1u<<v;U s=g.a[p];inside[pi][0]=lo(s);s&=s-1;inside[pi++][1]=lo(s);}
 g.a[v]=0;U todo=((1u<<n)-1)^(1u<<v),done=0;
 for(int t=0;t<n-1;t++){int best=-1,w=-1;for(U s=todo;s;s&=s-1){int x=lo(s),prior=pc(g.a[x]&done);if(t&&!prior)continue;
 int score=10*prior;for(U b=g.a[x];b;b&=b-1){U a=g.a[lo(b)];if(pc(a)==3)score+=pc(a&done)==2?22:pc(a&done);}if(score>best)best=score,w=x;}
 if(w<0)return false;order[t]=w;for(U b=g.a[w]&done;b;b&=b-1)adj[t][ac[t]++]=lo(b);
 for(U b=g.a[w];b;b&=b-1){U a=g.a[lo(b)],s=a&done;if(pc(a)==3&&pc(s)==2){int*i=checks[t][bc[t]++];i[0]=lo(s);s&=s-1;i[1]=lo(s);}}
 todo^=1u<<w;done|=1u<<w;}rec(0,0);return true;}};
Rel perm(Rel a,int p){Rel b;for(int i=0;i<87;i++){if((a.f>>i)&1)b.f|=B(1)<<perms[p][i];if((a.u>>i)&1)b.u|=B(1)<<perms[p][i];}return b;}
string hx(B x){char s[48];sprintf(s,"%016llx%016llx",(unsigned long long)(x>>64),(unsigned long long)x);return s;}
string graph6(G g){string s(1,char(63+n));int bits=0,v=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){v=2*v+((g.a[i]>>j)&1);if(++bits==6){s+=char(63+v);bits=v=0;}}if(bits)s+=char(63+(v<<(6-bits)));return s;}
int main(int argc,char**argv){n=atoi(argv[2]);if(argv[1][0]=='g'){gen();return 0;}init();map<Rel,string> reps;int ct=0;
 for(auto&h:readg(n))for(int v=0;v<n;v++){Search s;if(!s.run(h,v))continue;ct++;Rel r=s.res;int bp=0;for(int p=1;p<6;p++){auto z=perm(s.res,p);if(z<r)r=z,bp=p;}
 if(!reps.count(r))reps[r]=graph6(h)+" "+to_string(v)+" "+to_string(bp);}
 ofstream f("r"+to_string(n));for(auto&[r,rep]:reps)f<<hx(r.f)<<" "<<hx(r.u)<<" "<<rep<<"\n";cout<<n<<" checked "<<ct<<" pairs "<<reps.size()<<endl;}
'''
    (d/"s.cc").write_text(src)
    subprocess.run(["g++","-O3","-march=native","-std=c++17","s.cc","-o","s"],cwd=d,check=True)
rows={}
def absorb(n):
    for line in (d/f"r{n}").read_text().splitlines():
        a,b,g,v,p=line.split()
        rows.setdefault((int(a,16),int(b,16)),(g,int(v),int(p)))
for n,expected in zip(range(4,19,2),(1,2,5,19,85,509,4060,41301)):
    if not (d/f"c{n}").exists():
        subprocess.run(["./s","g",str(n)],cwd=d,check=True)
    assert (d/f"c{n}").stat().st_size == 4*n*expected
    if not (d/f"r{n}").exists():
        try:
            subprocess.run(["./s","s",str(n)],cwd=d,check=True,timeout=max(1,270-(time.monotonic()-start)))
        except subprocess.TimeoutExpired:
            print("timeout at parent order",n,flush=True)
            break
    absorb(n)
    print("order",n,"cumulative pairs",len(rows),"elapsed",round(time.monotonic()-start,2),flush=True)

# For the exceptional order-19 shore, the added vertex is number 19.
g=nx.from_graph6_bytes(b"RwDW@?A?o?@??A?B?K?@`?@_?BGCO?")
assert sorted(v for v,k in g.degree() if k==2)==[0,3,18]
g.add_edges_from((19,v) for v in (0,3,18))
(d/"c20").write_bytes(struct.pack("=20I",*(sum(1<<j for j in g[i]) for i in range(20))))
# All deletions of this parent are computed; retain only the specified deletion.
source=(d/"s.cc").read_text()
s2=source.replace("Search s;if(!s.run(h,v))", "if(v!=19)continue;Search s;if(!s.run(h,v))")
assert s2!=source
(d/"one.cc").write_text(s2)
subprocess.run(["g++","-O3","-march=native","-std=c++17","one.cc","-o","one"],cwd=d,check=True)
subprocess.run(["./one","s","20"],cwd=d,check=True)
absorb(20)
print("order-19 rep", (d/"r20").read_text().strip(),flush=True)
# Compact portable relations: 11 LE bytes of F then 11 LE bytes of U xor F.
keys=sorted(rows)
data=b"".join(a.to_bytes(11,"little")+(a^b).to_bytes(11,"little") for a,b in keys)
reps="\n".join(f"{rows[k][0]} {rows[k][1]} {rows[k][2]}" for k in keys)
(d/"pairs.bin").write_bytes(data)
(d/"objects.txt").write_text(reps)
print("pairs",len(keys),"packed",base64.b85encode(zlib.compress(data,9)).decode(),flush=True)
```
