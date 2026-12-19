```python
from pathlib import Path
import tempfile, subprocess, shutil, importlib.util, zlib, base64, itertools, collections, time
print("tools", {s:shutil.which(s) for s in ("g++","geng","nauty-geng","genreg")}, "modules", {s:bool(importlib.util.find_spec(s)) for s in ("igraph","pynauty","rdkit")}, flush=True)
src = r'''
#include <bits/stdc++.h>
using namespace std;
using G=vector<int>;using P=vector<G>;
int B(int i){return 1<<i;}
G mem(int m){G a;while(m){a.push_back(__builtin_ctz(m));m&=m-1;}return a;}
void flip(G&g,int u,int v){g[u]^=B(v);g[v]^=B(u);}
string key(const G&g,P p){
 for(;;){G ms;for(auto&c:p){int m=0;for(int u:c)m|=B(u);ms.push_back(m);}
 P q;for(auto&c:p){if(c.size()==1){q.push_back(c);continue;}map<string,G>d;
 for(int u:c){string s;for(int m:ms)s+=char(__builtin_popcount(m&g[u]));d[s].push_back(u);}
 for(auto&t:d)q.push_back(t.second);}if(q.size()==p.size())break;p=move(q);}
 int k=-1;for(int i=0;i<int(p.size());i++)if(p[i].size()>1&&(k<0||p[i].size()<p[k].size()))k=i;
 if(k<0){string s;int m=0,h=0;for(int i=1;i<int(p.size());i++)for(int j=0;j<i;j++){
 m=2*m+!!(g[p[i][0]]&B(p[j][0]));if(++h==6){s+=char(m+63);h=m=0;}}if(h)s+=char((m<<(6-h))+63);return s;}
 string best;for(int u:p[k]){P q=p;q[k].erase(find(q[k].begin(),q[k].end(),u));q.insert(q.begin()+k,G{u});auto s=key(g,move(q));if(best.empty()||s<best)best=s;}return best;
}
string g6(const G&g){string s(1,char(63+g.size()));int m=0,h=0;for(int i=1;i<int(g.size());i++)for(int j=0;j<i;j++){m=2*m+!!(g[i]&B(j));if(++h==6){s+=char(m+63);m=h=0;}}if(h)s+=char(63+(m<<(6-h)));return s;}
vector<G> cat[16];
void gen(int n){
 G vs(n);iota(vs.begin(),vs.end(),0);set<string>seen;
 auto add=[&](G g){if(seen.insert(key(g,{vs})).second)cat[n].push_back(g);};
 if(n==4)add({14,13,11,7});for(int k:{2,4,6})if(n-k>=4)for(auto&g:cat[n-k]){
 int x=n-k;vector<pair<int,int>>es;for(int i=0;i<x;i++)for(int j:mem(g[i]))if(i<j)es.emplace_back(i,j);
 if(k==2)for(int u=0;u<x;u++){G a=g;a.resize(n);G ns=mem(g[u]);flip(a,u,ns[1]);flip(a,x,ns[1]);flip(a,u,ns[2]);flip(a,x+1,ns[2]);flip(a,u,x);flip(a,u,x+1);flip(a,x,x+1);add(a);}
 for(int i=0;i<int(es.size());i++){auto [u,v]=es[i];G a=g;a.resize(n);flip(a,u,v);flip(a,u,x);
 if(k==2){flip(a,v,x);for(int j=0;j<i;j++){G b=a;auto [s,t]=es[j];flip(b,s,t);flip(b,s,x+1);flip(b,t,x+1);flip(b,x,x+1);add(b);}}
 if(k==4){flip(a,v,x+1);for(int j=1;j<4;j++)for(int h=0;h<j;h++)if(j+h!=1)flip(a,x+h,x+j);add(a);}
 if(k==6){flip(a,v,x);flip(a,x,x+1);flip(a,x+1,x+2);flip(a,x+1,x+3);for(int j=2;j<6;j++)for(int h=2;h<j;h++)if(j+h!=5)flip(a,x+h,x+j);add(a);}
 }}
}
map<string,int> ids;vector<string> names;int perms[6][90];
string norm(string s){int tab[32]={},k=0;for(char&x:s){int c=x-'0';if(!tab[c])tab[c]=++k;x='0'+tab[c]-1;}return s;}
void init(){set<string>all;for(int i=0;i<46656;i++){string s(6,'0');int j=i;for(auto&x:s){x+=j%6;j/=6;}if(s[0]!=s[1]&&s[2]!=s[3]&&s[4]!=s[5])all.insert(norm(s));}for(auto&s:all){ids[s]=names.size();names.push_back(s);}
 G p{0,1,2};int h=0;do{for(int i=0;i<int(names.size());i++){string t;for(int j:p)t+=names[i].substr(2*j,2);perms[h][i]=ids.at(norm(t));}h++;}while(next_permutation(p.begin(),p.end()));}
struct E{
 int ord[32],adj[32],col[32],pre[32],port[6],N,states[46656];vector<pair<int,int>> done[32];string mask;
 E(){for(int i=0;i<46656;i++){int j=i;string t(6,'0');for(int x=5;x>=0;x--){t[x]+=j%6;j/=6;}auto it=ids.find(norm(t));states[i]=it==ids.end()?-1:it->second;}}
 void dfs(int i,int k){if(i==N){int tab[32]={},q=0,h=0;for(int v:port){if(!tab[col[v]])tab[col[v]]=++q;h=6*h+tab[col[v]]-1;}auto&b=mask.at(states[h]);b=max(b,char(k<=4?'2':'1'));return;}
 int u=ord[i],a=B(k+1)-1,m=pre[u];while(m){a&=~B(col[__builtin_ctz(m)]);m&=m-1;}for(auto [v,z]:done[u]){int s=col[v],t=col[z];if(s==t)a&=~B(s);else a&=B(s)|B(t);}
 while(a){int c=__builtin_ctz(a);a&=a-1;col[u]=c;dfs(i+1,max(k,c+1));}}
 string run(const G&g,int d){
 int n=g.size(),orig=n-1;N=orig+3;fill(adj,adj+N,0);G ps=mem(g[d]);auto num=[&](int u){return u-(u>d);};
 for(int h=0;h<3;h++){port[2*h]=num(ps[h]);port[2*h+1]=orig+h;adj[orig+h]=B(num(ps[h]));}
 for(int u=0;u<n;u++)if(u!=d)for(int v:mem(g[u]))adj[num(u)]|=B(v==d?orig+int(find(ps.begin(),ps.end(),u)-ps.begin()):num(v));
 int reached=1;for(int a=0;a<orig;a++)for(int j:mem(reached))reached|=adj[j]&((1<<orig)-1);if(reached!=(1<<orig)-1)return "";
 int used=0;for(int i=0;i<N;i++){int best=-1,score=-1000;for(int v=0;v<N;v++)if(!(B(v)&used)){
 int s=(v>=orig?-38:0)+10*__builtin_popcount(used&adj[v]);for(int u=0;u<orig;u++)if(adj[u]&B(v)){int t=__builtin_popcount(used&adj[u]);s+=t==2?35:t==1?7:0;}if(s>score)score=s,best=v;}
 int v=ord[i]=best;pre[v]=used&adj[v];done[v].clear();for(int u=0;u<orig;u++)if(adj[u]&B(v)){G a=mem(used&adj[u]);if(a.size()==2)done[v].emplace_back(a[0],a[1]);}used|=B(v);}
 mask=string(names.size(),'0');dfs(0,0);return mask;
 }
};
int main(){
 init();E e;set<string> seen;ofstream out("rows");for(int n=4;n<=14;n+=2){gen(n);int total=0;for(auto&g:cat[n])for(int d=0;d<n;d++){
 auto s=e.run(g,d);if(s.empty())continue;total++;string best=s;int pmin=0;for(int p=1;p<6;p++){string t=s;for(int j=0;j<int(s.size());j++)t[perms[p][j]]=s[j];if(t<best)best=t,pmin=p;}
 if(seen.insert(best).second)out<<best<<" "<<g6(g)<<" "<<d<<" "<<pmin<<"\n";
 }out.flush();cout<<n<<" parents "<<cat[n].size()<<" rooted connected "<<total<<" cumulative pairs "<<seen.size()<<endl;}
}
'''
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d)
    (p/"src.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","src.cpp","-o","run"],cwd=p,check=True)
    try: subprocess.run(["./run"],cwd=p,check=True,timeout=240)
    except subprocess.TimeoutExpired: print("generation stopped at time bound; using flushed rows")
    rows=[line.split() for line in (p/"rows").read_text().splitlines()]
    names=sorted({tuple({x:i for i,x in enumerate(dict.fromkeys(t))}[x] for x in t) for t in itertools.product(range(6),repeat=6) if all(t[i]!=t[i+1] for i in [0,2,4])})
    ip={s:i for i,s in enumerate(names)}
    def canon(t): return tuple({x:i for i,x in enumerate(dict.fromkeys(t))}[x] for x in t)
    perm=[[ip[canon([t[i] for j in q for i in (2*j,2*j+1)])] for t in names] for q in itertools.permutations(range(3))]
    oriented=set()
    for s,*_ in rows:
        for q in perm:
            f=sum(1<<j for c,j in zip(s,q) if c=="2")
            u=sum(1<<j for c,j in zip(s,q) if c!="0")
            if u: oriented.add((f,u))
    fm=sorted({f for f,u in oriented},key=int.bit_count)
    minima=[f for f in fm if not any(z!=f and z&f==z for z in fm)]
    print("nonempty oriented",len(oriented),"distinct four masks",len(fm),"minimal four masks by size",sorted(collections.Counter(map(int.bit_count,minima)).items()))
    # Transfer exact oriented representatives across ephemeral runs. Encode
    # a mask by its ternary digits and keep graph6/root/permutation for expansion.
    data="\n".join(f"{int(s,3):x} {g} {d} {q}" for s,g,d,q in rows).encode()
    enc=base64.b85encode(zlib.compress(data,9)).decode()
    print("seed-transfer",len(enc),enc)
```
