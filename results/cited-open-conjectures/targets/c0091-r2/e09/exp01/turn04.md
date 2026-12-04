```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, itertools, collections, time, numpy as np
from functools import lru_cache

src = r'''
#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;using G=vector<int>;using P=vector<V>;
int B(int i){return 1<<i;}
V mem(int m){V r;while(m){r.push_back(__builtin_ctz(m));m&=m-1;}return r;}
void edge(G&g,int a,int b){g[a]^=B(b);g[b]^=B(a);}
string graph6(const G&g,const V&v){int m=0,k=0;string s(1,char(63+v.size()));for(int i=1;i<(int)v.size();i++)for(int j=0;j<i;j++){
m=2*m+!!(g[v[i]]&B(v[j]));if(++k==6){s+=char(m+63);m=k=0;}}if(k)s+=char(63+(m<<(6-k)));return s;}
string can(const G&g,P p){
for(;;){V ms;for(auto&c:p){int m=0;for(int u:c)m|=B(u);ms.push_back(m);}P q;for(auto&c:p){if(c.size()==1){q.push_back(c);continue;}map<string,V>d;for(int u:c){string s;for(int m:ms)s+=char(__builtin_popcount(m&g[u]));d[s].push_back(u);}for(auto&kv:d)q.push_back(kv.second);}if(q.size()==p.size())break;p=move(q);}
int k=-1;for(int i=0;i<int(p.size());i++)if(p[i].size()>1&&(k<0||p[i].size()<p[k].size()))k=i;
if(k<0){V v;for(auto&c:p)v.push_back(c[0]);return graph6(g,v);}
string best;for(int u:p[k]){P q=p;q[k].erase(find(q[k].begin(),q[k].end(),u));q.insert(q.begin()+k,V{u});auto s=can(g,move(q));if(best.empty()||s<best)best=s;}return best;
}
vector<G> cat[20];
void gen(int n){set<string>seen;V vs(n);iota(vs.begin(),vs.end(),0);auto add=[&](G a){if(seen.insert(can(a,{vs})).second)cat[n].push_back(move(a));};if(n==4)add({14,13,11,7});for(int k:{2,4,6})if(n-k>=4)for(auto&g:cat[n-k]){int x=n-k;vector<pair<int,int>>es;for(int i=0;i<x;i++)for(int j:mem(g[i]))if(i<j)es.emplace_back(i,j);
if(k==2)for(int u=0;u<x;u++){G a=g;a.resize(n);V t=mem(g[u]);edge(a,u,t[1]);edge(a,x,t[1]);edge(a,u,t[2]);edge(a,x+1,t[2]);edge(a,u,x);edge(a,u,x+1);edge(a,x,x+1);add(a);}
for(int i=0;i<int(es.size());i++){auto [u,v]=es[i];G a=g;a.resize(n);edge(a,u,v);edge(a,u,x);
if(k==2){edge(a,v,x);for(int j=0;j<i;j++){auto [s,t]=es[j];G b=a;edge(b,s,t);edge(b,s,x+1);edge(b,t,x+1);edge(b,x,x+1);add(b);}}
if(k==4){edge(a,v,x+1);for(int j=1;j<4;j++)for(int h=0;h<j;h++)if(j+h!=1)edge(a,x+j,x+h);add(a);}
if(k==6){edge(a,v,x);edge(a,x,x+1);edge(a,x+1,x+2);edge(a,x+1,x+3);for(int j=2;j<6;j++)for(int h=2;h<j;h++)if(j+h!=5)edge(a,x+j,x+h);add(a);}
}}}
int lut[46656],pm[6][87];vector<string>names;map<string,int> ids;
string norm(string s){int tab[32]={},k=0;for(char&x:s){int c=x-'0';if(!tab[c])tab[c]=++k;x='0'+tab[c]-1;}return s;}
void init(){set<string>a;for(int i=0;i<46656;i++){string s(6,'0');int j=i;for(auto&x:s){x+=j%6;j/=6;}if(s[0]!=s[1]&&s[2]!=s[3]&&s[4]!=s[5])a.insert(norm(s));}for(auto&s:a){ids[s]=names.size();names.push_back(s);}if(names.size()!=87)abort();for(int i=0;i<46656;i++){string s(6,'0');int j=i;for(int t=5;t>=0;t--){s[t]+=j%6;j/=6;}auto it=ids.find(norm(s));lut[i]=it==ids.end()?-1:it->second;}
V p{0,1,2};int h=0;do{for(int j=0;j<87;j++){string s;for(int k:p)s+=names[j].substr(2*k,2);pm[h][j]=ids.at(norm(s));}h++;}while(next_permutation(p.begin(),p.end()));}
int index6(const array<int,6>&a,const int*c){int t[32]={},k=0,h=0;for(int v:a){int x=c[v];if(!t[x])t[x]=++k;h=6*h+t[x]-1;}return lut[h];}
struct Search{int n=0,lim=0,ord[32],pre[32],col[32];G g;V stars;vector<pair<int,int>>last[32];vector<array<int,6>>ports;string mask;set<V>tuples;
void prep(){int used=0;for(int i=0;i<n;i++){int v=-1,score=-1000;for(int j=0;j<n;j++)if(!(B(j)&used)){int s=10*__builtin_popcount(used&g[j])+__builtin_popcount(g[j]);for(int a:stars)if(a&B(j)){int z=__builtin_popcount(a&used);s+=z==2?35:z==1?7:0;}if(s>score)score=s,v=j;}
ord[i]=v;pre[v]=used&g[v];last[v].clear();for(int a:stars)if(a&B(v)){int t=a&used;if(__builtin_popcount(t)==2){int j=__builtin_ctz(t);last[v].emplace_back(j,__builtin_ctz(t-B(j)));}}used|=B(v);}}
void dfs(int i,int k){if(i==n){if(!lim){int z=index6(ports[0],col);mask.at(z)=max(mask[z],char(k<=4?'2':'1'));}else{V t;for(auto&p:ports)t.push_back(index6(p,col));tuples.insert(t);}return;}
int u=ord[i],a=B(min(k+1,lim?lim:n))-1,m=pre[u];while(m){a&=~B(col[__builtin_ctz(m)]);m&=m-1;}for(auto [v,z]:last[u]){int j=col[v],h=col[z];if(j==h)a&=~B(j);else a&=B(j)|B(h);}while(a){int c=__builtin_ctz(a);a&=a-1;col[u]=c;dfs(i+1,max(k,c+1));}}
string shore(const G&h,int d){int orig=h.size()-1;n=orig+3;g.assign(n,0);stars.clear();ports.resize(1);lim=0;auto ix=[&](int v){return v-(v>d);};V ns=mem(h[d]);for(int i=0;i<3;i++){ports[0][2*i]=ix(ns[i]);ports[0][2*i+1]=orig+i;edge(g,ix(ns[i]),orig+i);}for(int i=0;i<=orig;i++)if(i!=d)for(int j:mem(h[i]))if(j<i&&j!=d)edge(g,ix(i),ix(j));
int reach=1;for(int j=0;j<n;j++){int t=reach;while(t){reach|=g[__builtin_ctz(t)];t&=t-1;}}if(reach!=B(n)-1)return "";
for(int i=0;i<orig;i++)stars.push_back(g[i]);mask=string(87,'0');prep();dfs(0,0);return mask;}
void gp(V S,ostream&out){vector<V>nb(14);G h(14);for(int i=0;i<7;i++){edge(h,i,(i+1)%7);edge(h,i,7+i);edge(h,7+i,7+(i+2)%7);}for(int i=0;i<14;i++)nb[i]=mem(h[i]);int own[14][3],other[14][3];n=0;
for(int v=0;v<14;v++){bool split=count(S.begin(),S.end(),v);for(int j=0;j<3;j++)own[v][j]=split?n+j:n;n+=split?3:1;}g.assign(n,0);stars.clear();ports.clear();for(int v=0;v<14;v++){int st=0;for(int j=0;j<3;j++){int u=nb[v][j];int x=own[u][find(nb[u].begin(),nb[u].end(),v)-nb[u].begin()];other[v][j]=x;st|=B(x);if(u>v)edge(g,own[v][j],x);}if(!count(S.begin(),S.end(),v))stars.push_back(st);}
for(int v:S){array<int,6>p;for(int i=0;i<3;i++)p[2*i]=own[v][i],p[2*i+1]=other[v][i];ports.push_back(p);}tuples.clear();lim=4;prep();dfs(0,0);for(auto&t:tuples){for(int v:S)out<<v<<" ";out<<"|";for(int j:t)out<<" "<<j;out<<"\n";}}
};
int cv[12];ofstream tr;array<int,6> view[4]={{0,1,6,7,11,10},{2,3,8,9,7,6},{4,5,10,11,9,8},{0,1,2,3,4,5}};
void tri(int i,int k){if(i==12){unsigned char t[5];for(int j=0;j<4;j++)t[j]=index6(view[j],cv);t[4]=k;tr.write((char*)t,5);return;}for(int c=0;c<=k;c++)if(!(i%2&&cv[i-1]==c)){cv[i]=c;tri(i+1,max(k,c+1));}}
int main(int argc,char**argv){init();Search e;{ofstream f("gp");for(int a:{0,7}){e.gp({a},f);for(int b=a+1;b<14;b++){int delta=b%7;if(a==7||b<7){if(delta>3)continue;}else if(delta>3)continue;e.gp({a,b},f);}}}tr.open("tri",ios::binary);tri(0,0);tr.close();
set<string>seen;ofstream out("rows");for(int n=4;n<=atoi(argv[1]);n+=2){gen(n);V vs(n);iota(vs.begin(),vs.end(),0);for(auto&g:cat[n])for(int d=0;d<n;d++){auto s=e.shore(g,d);if(s.empty())continue;string best=s;int pmin=0;for(int p=1;p<6;p++){string t=s;for(int j=0;j<87;j++)t[pm[p][j]]=s[j];if(t<best)best=t,pmin=p;}if(seen.insert(best).second){out<<n<<" "<<best<<" "<<graph6(g,vs)<<" "<<d<<" "<<pmin<<"\n";out.flush();}}cout<<"seed parents "<<n<<": "<<cat[n].size()<<", cumulative pairs "<<seen.size()<<endl;}}
'''
def canon(t):
    m={x:i for i,x in enumerate(dict.fromkeys(t))}
    return tuple(m[x] for x in t)
states=sorted({canon(t) for t in itertools.product(range(6),repeat=6) if all(t[i]!=t[i+1] for i in (0,2,4))})
perm=[[states.index(canon([a for j in p for a in t[2*j:2*j+2]])) for t in states] for p in itertools.permutations(range(3))]
def bits(m):
    while m:
        lo=m&-m;yield lo.bit_length()-1;m^=lo
def per(m,p):return sum(1<<p[j] for j in bits(m))
def orientations(f,u):
    return [(per(f,p),per(u,p)) for p in perm]
start=time.monotonic()
with TemporaryDirectory(dir=".") as d:
    w=Path(d);(w/"g.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","g.cpp","-o","g"],cwd=w,check=True)
    try:subprocess.run(["./g","16"],cwd=w,check=True,timeout=122)
    except subprocess.TimeoutExpired:print("seed generation time cap; completed representatives retained",flush=True)
    rows=[line.split() for line in (w/"rows").read_text().splitlines()]
    lib={}; seed={}
    for n,s,g,v,q in rows:
        f=sum(1<<i for i,c in enumerate(s) if c=="2");u=sum(1<<i for i,c in enumerate(s) if c!="0")
        if not u:continue
        fam=orientations(f,u);seed[min(fam)]=int(n)-1
        for p,(a,b) in enumerate(fam):
            lib.setdefault((a,b),(int(n)-1,(g,int(v),int(q),p)))
    tr=np.fromfile(w/"tri",np.uint8).reshape(-1,5)
    print("global triangle equality partitions",len(tr),"at four",int((tr[:,4]<=4).sum()),flush=True)
    def table(t):
        A=np.zeros((87,87,87,2),dtype=np.uint64)
        np.bitwise_or.at(A,(t[:,0],t[:,1],t[:,2],t[:,3]//64),np.left_shift(np.uint64(1),(t[:,3]%64).astype(np.uint64)))
        return A
    T=[table(tr[tr[:,4]<=4]),table(tr)];del tr
    by=collections.defaultdict(list)
    for r,(n,_) in lib.items():by[n].append(r)
    @lru_cache(maxsize=256)
    def two(x,y,h):
        return np.bitwise_or.reduce(np.bitwise_or.reduce(T[h][list(bits(x))],axis=0)[list(bits(y))],axis=0)
    def compose(a,b,c,h):
        z=np.bitwise_or.reduce(two(a[h],b[h],h)[list(bits(c[h]))],axis=0)
        return int(z[0])+(int(z[1])<<64)
    new={};seen=set();tested=0
    for i,j,k in itertools.combinations_with_replacement([3,5,7,9,11,13],3):
        if i+j+k!=19:continue
        for a,b,c in itertools.product(by[i],by[j],by[k]):
            tested+=1
            r=(compose(a,b,c,0),compose(a,b,c,1))
            if r in seen:continue
            covers=orientations(*r);seen.update(covers);key=min(covers)
            if r[1] and key not in seed:
                new[key]=(a,b,c)
                for p,t in enumerate(covers):lib.setdefault(t,(19,(a,b,c,p)))
    print("order19 oriented triangle triples",tested,"nonseed pairs",len(new),
          "sizes",sorted(collections.Counter((f.bit_count(),u.bit_count()) for f,u in new).items()),flush=True)
    for r,(a,b,c) in new.items():
        if tuple(x.bit_count() for x in r)==(51,62):
            orient=orientations(compose(a,b,c,0),compose(a,b,c,1)).index(r)
            print("order19 51/62 rep",hex(r[0]),hex(r[1]),"pieces",*[lib[t][1] for t in (a,b,c)],"output-perm",orient)
    fm=sorted({f for f,u in lib},key=lambda f:(f.bit_count(),f))
    minima=[]
    for f in fm:
        if not any(z&f==z for z in minima):minima.append(f)
    print("nonempty oriented pairs",len(lib),"four masks",len(fm),"minimal",len(minima),flush=True)
    print("minimal masks, up to port order (hex):",*[format(f,"x") for f in minima if f==min(per(f,p) for p in perm)])
    proj=collections.defaultdict(list)
    for line in (w/"gp").read_text().splitlines():
        l,r=line.split("|");proj[tuple(map(int,l.split()))].append(tuple(map(int,r.split())))
    for S,words in sorted(proj.items(),key=lambda x:(len(x[0]),x[0])):
        if len(S)==1:
            covered=sum(1<<t[0] for t in words)
            bad=[(f,) for f in minima if not f&covered]
        else:
            succ=[0]*87
            for x,y in words:succ[x]|=1<<y
            bad=[]
            for f in minima:
                sup=0
                for x in bits(f):sup|=succ[x]
                bad.extend((f,g) for g in minima if not g&sup)
        print("selected",S,"projected four witnesses",len(words),"uncovered minimal tuples",len(bad),
              "first",[[hex(x) for x in t] for t in bad[:2]])
    print("elapsed",round(time.monotonic()-start,1))
```
