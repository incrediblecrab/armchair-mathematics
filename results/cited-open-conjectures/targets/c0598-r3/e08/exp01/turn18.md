```python
from itertools import combinations
import networkx as nx
import tempfile, subprocess, shutil, os

# Missing-parent census, concentrating on the three outstanding inner degrees.
# Use an early necessary condition on row prefixes: a single roamer must
# still fail to clear each B-component using the selected exterior vertices.
# No future row can undo a clearance using only those forced cop moves.
src=r'''
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using G=vector<int>;using K=unsigned long long;
int pc(int s){return __builtin_popcount((unsigned)s);}
int ix(int s){return __builtin_ctz((unsigned)s);}
void edge(G&a,int i,int j){a[i]|=1<<j;a[j]|=1<<i;}
G grow(G a,int s){int n=a.size();a.push_back(s);for(;s;s&=s-1)a[ix(s)]|=1<<n;return a;}
G base(const G&r,const G&ss){int w=r.size();G a=r;a.resize(w+1+ss.size());for(int j=0;j<(int)ss.size();++j){edge(a,w,w+1+j);for(int s=ss[j];s;s&=s-1)edge(a,ix(s),w+1+j);}return a;}
G comps(const G&a,int s){G v;while(s){int u=s&-s,c=0;while(u){int b=u&-u;u-=b;c|=b;u|=a[ix(b)]&s&~c;}v.push_back(c);s&=~c;}return v;}
bool path(const G&l,const G&h,int i,int f,int k){int s=l[i]&~f;if(k==1)return s;
 for(;s;s&=s-1)if(path(l,h,ix(s),f|h[i]|(1<<i),k-1))return true;return false;}
bool p6(const G&l,const G&h){for(int i=0;i<(int)l.size();++i)if(path(l,h,i,1<<i,5))return true;return false;}
bool copwin(const G&a,int C){
 while(C&(C-1)){bool change=false;for(int s=C;s&&!change;s&=s-1){int i=ix(s),u=(a[i]|(1<<i))&C;
 for(int t=a[i]&C;t;t&=t-1){int j=ix(t);if(!(u&~(a[j]|(1<<j)))){C^=1<<i;change=true;break;}}}
 if(!change)return false;}return true;
}
bool one(const G&l,const G&h,int U){
 int n=l.size(),T[24],Q[24];for(int i=0;i<n;++i)if(!(T[i]=U&~(l[i]|(1<<i))))return false;
 for(;;){for(int i=0;i<n;++i){int u=T[i];for(int s=T[i];s;s&=s-1)u|=h[ix(s)];Q[i]=u;}
 bool ch=false;for(int i=0;i<n;++i){int u=T[i];for(int s=l[i]|(1<<i);s;s&=s-1)u&=Q[ix(s)];
 if(!u)return false;ch|=u!=T[i];T[i]=u;}if(!ch)return true;}
}
bool two(const G&a,int U){
 int n=a.size(),cl[24],T[24][24],Q[24][24],I[24][24];
 for(int i=0;i<n;++i)cl[i]=a[i]|(1<<i);
 for(int i=0;i<n;++i)for(int j=0;j<=i;++j){int u=U&~(cl[i]|cl[j]);if(!u)return false;T[i][j]=T[j][i]=u;}
 for(;;){for(int i=0;i<n;++i)for(int j=0;j<=i;++j){int u=T[i][j];for(int s=u;s;s&=s-1)u|=a[ix(s)];Q[i][j]=Q[j][i]=u;}
 for(int i=0;i<n;++i)for(int j=0;j<n;++j){int u=U;for(int s=cl[i];s&&u;s&=s-1)u&=Q[ix(s)][j];I[i][j]=u;}
 bool ch=false;for(int i=0;i<n;++i)for(int j=0;j<=i;++j){int u=T[i][j];for(int s=cl[j];s&&u;s&=s-1)u&=I[i][ix(s)];if(!u)return false;ch|=u!=T[i][j];T[i][j]=T[j][i]=u;}if(!ch)return true;}
}
G del(const G&a,int i){G b;for(int j=0;j<(int)a.size();++j)if(j!=i)b.push_back((a[j]&((1<<i)-1))|((a[j]>>(i+1))<<i));return b;}
K canon(const G&a,G cells){
 for(;;){G ref;
 for(int C:cells){
  if(!(C&(C-1))){ref.push_back(C);continue;}
  map<K,int> groups;for(int s=C;s;s&=s-1){int i=ix(s);K k=0;for(int D:cells)k=(k<<4)|pc(a[i]&D);groups[k]|=1<<i;}
  for(auto kv:groups)ref.push_back(kv.second);
 }if(ref.size()==cells.size())break;cells.swap(ref);}
 int at=-1;
 for(int i=0;i<(int)cells.size();++i)if(pc(cells[i])>1&&(at<0||pc(cells[i])<pc(cells[at])))at=i;
 if(at<0){K k=0;for(int i=1;i<(int)cells.size();++i)for(int j=0;j<i;++j)k=2*k+bool(a[ix(cells[i])]&cells[j]);return k;}
 K best=~K(0);int tried=0,C=cells[at];
 for(int s=C;s;s&=s-1){int b=s&-s,i=ix(b);bool twin=false;
 for(int t=tried;t;t&=t-1)if(!((a[i]^a[ix(t)])&~(b|(t&-t)))){twin=true;break;}
 if(twin)continue;tried|=b;G next=cells;next[at]=b;next.insert(next.begin()+at+1,C^b);
 best=min(best,canon(a,next));}return best;
}
vector<char> rows(const G&a,bool pendant){
 int n=a.size(),F=(1<<n)-1;vector<char>ok(F+1,1);
 for(int z=1;z<=F;++z){int k=pc(z);if(k!=5&&!(pendant&&k==4))continue;
 int ds=0;bool valid=true;for(int t=z;t;t&=t-1){int d=pc(a[ix(t)]&z);if(d>2){valid=false;break;}ds+=d;}
 if(!valid||(k==4?ds!=6:(ds!=6&&ds!=8)))continue;
 G cs=comps(a,z);if(cs.size()>(k==4?1u:2u))continue;int ends[2]={};
 for(int i=0;i<(int)cs.size();++i)for(int s=cs[i];s;s&=s-1)if(pc(a[ix(s)]&cs[i])<=1)ends[i]|=s&-s;
 auto reject=[&](int pat){int free=F^z,s=free;for(;;){ok[pat|s]=0;if(!s)break;s=(s-1)&free;}};
 for(int x=ends[0];x;x&=x-1)if(cs.size()==1)reject(x&-x);else for(int y=ends[1];y;y&=y-1)reject((x&-x)|(y&-y));
 }return ok;
}
using Clock=chrono::steady_clock;
auto start=Clock::now();
double now(){return chrono::duration<double>(Clock::now()-start).count();}
vector<G> extend(const vector<G>&prev,int cap){
 unordered_map<K,G> next;for(auto&a:prev){int n=a.size(),allow=0;for(int i=0;i<n;++i)if(pc(a[i])<cap)allow|=1<<i;
 auto ok=rows(a,false);
 for(int s=allow;s;s=(s-1)&allow)if(pc(s)<=cap&&ok[s]){G b=grow(a,s);K k=canon(b,{(1<<(n+1))-1});next.emplace(k,b);}}
 vector<G> ans;for(auto&kv:next)ans.push_back(kv.second);sort(ans.begin(),ans.end());return ans;
}

int d,n,w,F,D;G B,Cs,S,ids,degree,extdeg,need;vector<G>opt;
map<string,long long> cnt;double until;int steps;bool stopped;
bool timer(){if((++steps&4095)==0&&now()>=until)stopped=true;return stopped;}
void complete(G l,G h){
 if(timer())return;
 for(int i=0;i<n;++i)if(pc(l[i])==d)for(int s=h[i]&~l[i];s;s&=s-1){h[i]&=~(s&-s);h[ix(s)]&=~(1<<i);}
 for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(i!=j&&!(h[i]&~(l[j]|(1<<i)|(1<<j))))return;
 if(p6(l,h))return;
 G work;for(int i=0;i<n;++i)for(int c:comps(h,F&~(l[i]|(1<<i))))if(c&~(h[i]|(1<<i))){
 if(pc(c)<4)return;work.push_back(c);}
 sort(work.begin(),work.end());work.erase(unique(work.begin(),work.end()),work.end());
 for(int c:work)if(!one(l,h,c))return;
 int best=-1,x=-1,y=-1;for(int i=w+1;i<n;++i)for(int s=h[i]&~l[i];s;s&=s-1){int j=ix(s),v=pc(l[i])+pc(l[j]);if(i<j&&v>best){best=v;x=i;y=j;}}
 if(x!=-1){++cnt["split"];G a=l;edge(a,x,y);complete(a,h);h[x]&=~(1<<y);h[y]&=~(1<<x);complete(l,h);return;}
 ++cnt["two_cop_checks"];if(!two(l,F))return;
 for(int i=0;i<n;++i){G a=del(l,i);int U=(1<<(n-1))-1;if(comps(a,U).size()==1&&two(a,U)){++cnt["hard_parent"];return;}}
 ++cnt["no_parent_models"];
 auto ok=rows(l,true);G live;int allow=0;for(int i=0;i<n;++i)if(pc(l[i])<D)allow|=1<<i;
 for(int s=allow;s;s=(s-1)&allow)if(pc(s)<D&&ok[s]&&two(grow(l,s),F))live.push_back(s);
 printf("H n=%d inner=%d live=%zu R",n,d,live.size());for(int a:l)printf(" %d",a);printf(" rows");for(int a:live)printf(" %d",a);puts("");fflush(stdout);
}
void rec(int lo,int covered,const G&dem){
 if(timer())return;
 int z=ids.size(),left=d-z;
 if(!left){for(int c:Cs)if(!(c&covered))return;for(int v:dem)if(v)return;
 ++cnt["profiles"];G ss;for(int i:ids)ss.push_back(S[i]);G l=base(B,ss),h=l;
 for(int i=0;i<d;++i)for(int j=0;j<i;++j){int o=opt[ids[i]][ids[j]];if(o&2)edge(h,w+1+i,w+1+j);if(o==2)edge(l,w+1+i,w+1+j);}
 complete(l,h);return;}
 if(z==3 || z==5){G ss;for(int i:ids)ss.push_back(S[i]);G l=base(B,ss),h=l;
 for(int i=0;i<z;++i)for(int j=0;j<i;++j){int o=opt[ids[i]][ids[j]];if(o&2)edge(h,w+1+i,w+1+j);if(o==2)edge(l,w+1+i,w+1+j);}
 if(p6(l,h))return;for(int c:Cs)if(!one(l,h,c))return;}
 for(int i=lo;i<(int)S.size()&&!stopped;++i){int s=S[i];bool ok=true;
 for(int b=s;b;b&=b-1)if(degree[ix(b)]>=d){ok=false;break;}if(!ok)continue;
 int e=1+pc(s);for(int j=0;j<z;++j){int o=opt[ids[j]][i];if(!o||(o==2&&extdeg[j]>=d)){ok=false;break;}e+=o==2;}if(!ok||e>d)continue;
 G nd=dem;for(int b=s;b;b&=b-1){int a=ix(b);nd[a]&=s;if(nd[a]&&degree[a]+1==d){ok=false;break;}}
 if(!ok)continue;
 for(int b=s;b;b&=b-1)++degree[ix(b)];
 for(int j=0;j<z;++j)extdeg[j]+=opt[ids[j]][i]==2;
 ids.push_back(i);extdeg.push_back(e);rec(i,covered|s,nd);extdeg.pop_back();ids.pop_back();
 for(int j=0;j<z;++j)extdeg[j]-=opt[ids[j]][i]==2;
 for(int b=s;b;b&=b-1)--degree[ix(b)];
 }
}
void search(const G&b){
 B=b;Cs=comps(B,(1<<w)-1);S.clear();degree.clear();int allow=0;
 for(int c:Cs)if(copwin(B,c))return;++cnt["hard_seeds"];
 for(int i=0;i<w;++i){degree.push_back(pc(B[i]));if(degree.back()<d)allow|=1<<i;}
 need.assign(w,0);
 for(int i=0;i<w;++i)for(int j=0;j<w;++j)if(i!=j&&!(B[i]&~(B[j]|(1<<j)))){
 if(!(allow&(1<<i)))return;need[i]|=1<<j;}
 auto okrows=rows(B,true);
 for(int s=allow;s;s=(s-1)&allow){if(pc(s)>=d||!okrows[s])continue;G a=base(B,{s});
 bool ok=true;for(int c:Cs)if(!one(a,a,c)){ok=false;break;}if(ok)S.push_back(s);}
 if(S.empty())return;
 for(int i=0;i<w;++i){int m=need[i];for(int s:S)if(s&(1<<i))m&=s;if(m)return;}
 ++cnt["rows_and_separation"];opt.assign(S.size(),G(S.size()));
 for(int i=0;i<(int)S.size();++i){
 G half=base(B,{S[i]});auto table=rows(half,false);
 for(int j=0;j<=i;++j){G a=base(B,{S[i],S[j]});int o=0;
 for(int e=0;e<2;++e){if(e)edge(a,w+1,w+2);
 if(!table[S[j]|(1<<w)|(e<<(w+1))])continue;bool ok=true;for(int s:a)if(pc(s)>d)ok=false;if(!ok)continue;
 for(int c:Cs)if(!one(a,a,c)){ok=false;break;}if(ok)o|=1<<e;}
 opt[i][j]=opt[j][i]=o;}}
 rec(0,0,need);
}
int main(){
 vector<G> atlas[8];int k;while(scanf("%d",&k)==1){G a(k);for(int&v:a)if(scanf("%d",&v)!=1)return 2;atlas[k].push_back(a);}
 vector<vector<G>> L(10);
 for(int t=4;t<=7;++t)for(auto&a:atlas[t])if(!p6(a,a))L[t].push_back(a);
 vector<G> root7;
 for(auto&a:L[7]){bool ok=true;for(int v:a)if(pc(v)>6)ok=false;if(ok)root7.push_back(a);}
 L[8]=extend(root7,6);
 for(auto job:vector<pair<int,int>>{{15,6},{15,7},{16,6}}){
 n=job.first;d=job.second;w=n-1-d;F=(1<<n)-1;D=22-n;
 double deadline=min(272.0,now()+(n==16?200.0:(d==7?65.0:83.0)));
 if(w==9)L[9]=extend(L[8],6);
 vector<G> seeds=L[w];
 for(int u=4;2*u<=w;++u){int v=w-u;for(int i=0;i<(int)L[u].size();++i){
 auto&a=L[u][i];if(copwin(a,(1<<u)-1))continue;
 for(int j=(u==v?i:0);j<(int)L[v].size();++j){auto&b=L[v][j];if(copwin(b,(1<<v)-1))continue;
 G both=a;for(int s:b)both.push_back(s<<u);seeds.push_back(both);}}}
 cnt.clear();int p=0;vector<int>slow;
 for(;p<(int)seeds.size()&&now()<deadline;++p){
 stopped=false;steps=0;until=min(deadline,now()+0.45);search(seeds[p]);if(stopped)slow.push_back(p);}
 printf("LEDGER outer=%d R=%d inner=%d seeds=%zu visited=%d slow=%zu",D,n,d,seeds.size(),p,slow.size());
 for(auto&kv:cnt)printf(" %s=%lld",kv.first.c_str(),kv.second);printf(" slow_indices");for(int i:slow)printf(" %d",i);puts("");fflush(stdout);
 }
}
'''
data="".join(" ".join(map(str,(len(g),*(sum(1<<j for j in g[i]) for i in g))))+"\n"
             for g in nx.graph_atlas_g() if 4<=len(g)<=7 and nx.is_connected(g))
with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"rest.cpp")
    with open(path,"w") as f:f.write(src)
    exe=os.path.join(td,"rest")
    subprocess.run([shutil.which("c++"),"-O3","-std=c++17",path,"-o",exe],check=True)
    try: output=subprocess.check_output([exe],input=data,text=True,timeout=281)
    except subprocess.TimeoutExpired as e:
        output=(e.stdout or b"").decode()
        print("TIME LIMIT: unfinished seeds are not exclusions")
    unique={}
    for line in output.splitlines():
        if not line.startswith("H "):
            print(line)
            continue
        desc,tail=line.split(" R ")
        vals,rs=tail.split(" rows")
        A=tuple(map(int,vals.split()))
        g=nx.from_dict_of_lists({i:[j for j in range(len(A)) if a>>j&1]
                                 for i,a in enumerate(A)})
        bucket=unique.setdefault((len(A),tuple(sorted(map(int.bit_count,A)))),[])
        if not any(nx.is_isomorphic(g,h) for h in bucket):
            bucket.append(g)
            print(line)
```

