```python
from itertools import combinations
from collections import Counter
import networkx as nx
import tempfile, subprocess, shutil, os

# Finish the inner degree-four slice at |R|=13. The eight vertices outside
# N[w] may split: in a minimal core the only split is C4+C4. Generate
# connected eight-vertex seeds from the atlas, without assuming that deleting
# a vertex preserves cop number. Also finish the two positive degree-six cores.
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b

def p6(A):
    def go(i,f,k):
        opt=A[i]&~f
        return bool(opt) if k==1 else any(go(j,f|A[i]|1<<i,k-1) for j in bits(opt))
    return any(go(i,1<<i,5) for i in range(len(A)))

def one_win(A):
    c=(1<<len(A))-1
    while c&(c-1):
        for i in bits(c):
            ci=(A[i]|1<<i)&c
            if any(not(ci&~(A[j]|1<<j)) for j in bits(A[i]&c)):
                c^=1<<i
                break
        else: return False
    return True

buckets={}
seeds=[]
for g in nx.graph_atlas_g():
    if len(g)!=7 or not nx.is_connected(g): continue
    B=tuple(sum(1<<j for j in g[i]) for i in range(7))
    if max(map(int.bit_count,B))>4 or p6(B): continue
    cap=sum(1<<i for i in range(7) if B[i].bit_count()<4)
    for s in range(1,128):
        if s&~cap or s.bit_count()>4: continue
        A=tuple(a|(((s>>i)&1)<<7) for i,a in enumerate(B))+(s,)
        if p6(A) or one_win(A): continue
        key=tuple(sorted((a.bit_count(),sum((a&A[j]).bit_count() for j in bits(a)))
                         for a in A))
        graph=nx.from_dict_of_lists({i:list(bits(a)) for i,a in enumerate(A)})
        bucket=buckets.setdefault(key,[])
        if any(nx.is_isomorphic(graph,h) for h in bucket): continue
        bucket.append(graph)
        seeds.append(A)
seeds.append((10,5,10,5,160,80,160,80))
print("inner degree 4: connected seeds, split seeds",len(seeds)-1,1,flush=True)

src=r'''
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using G=vector<int>;
int pc(int s){return __builtin_popcount((unsigned)s);}
int ix(int s){return __builtin_ctz((unsigned)s);}
void edge(G&a,int i,int j){a[i]|=1<<j;a[j]|=1<<i;}
bool path(const G&l,const G&h,int i,int block,int left){
 int s=l[i]&~block;if(left==1)return s;
 for(;s;s&=s-1)if(path(l,h,ix(s),block|h[i]|(1<<i),left-1))return true;
 return false;
}
bool p6(const G&l,const G&h){for(int i=0;i<(int)l.size();++i)if(path(l,h,i,1<<i,5))return true;return false;}
G components(const G&a,int s){
 G cs;while(s){int u=s&-s,c=0;while(u){int b=u&-u;u-=b;c|=b;u|=a[ix(b)]&s&~c;}cs.push_back(c);s&=~c;}return cs;
}
bool escape(const G&l,const G&h,int U,int k){
 int n=l.size(),size=1;for(int z=0;z<k;++z)size*=n;
 G cl(n),ch(n),T(size),Q(size),I(size);
 for(int i=0;i<n;++i){cl[i]=l[i]|(1<<i);ch[i]=h[i]|(1<<i);}
 for(int i=0;i<size;++i){int u=U,t=i;for(int z=0;z<k;++z,t/=n)u&=~cl[t%n];if(!(T[i]=u))return false;}
 for(;;){
  for(int i=0;i<size;++i){int u=0;for(int s=T[i];s;s&=s-1)u|=ch[ix(s)];Q[i]=u&U;}
  for(int z=0,stride=1;z<k;++z,stride*=n){
   for(int a=0;a<size;a+=n*stride)for(int b=0;b<stride;++b)
    for(int t=0;t<n;++t){int u=U;for(int s=cl[t];s;s&=s-1)u&=Q[a+b+ix(s)*stride];I[a+b+t*stride]=u;}
   Q.swap(I);
  }
  bool change=false;
  for(int i=0;i<size;++i){int u=Q[i]&T[i];if(!u)return false;change|=T[i]!=u;T[i]=u;}
  if(!change)return true;
 }
}
G base(const G&r,const G&ss){
 int w=r.size();G a=r;a.resize(w+1+ss.size());for(int j=0;j<(int)ss.size();++j){
 int x=w+1+j;edge(a,w,x);for(int s=ss[j];s;s&=s-1)edge(a,x,ix(s));}return a;
}
int stage,d,n,w,k,full,seed;
G r,S,cs,masks;
vector<G> pairOpt;
map<const char*,long long> unused;
map<string,long long> cnt;
bool cap(const G&a){for(int s:a)if(pc(s)>d)return false;return true;}
bool rootok(const G&a){for(int c:cs)if(!escape(a,a,c,k))return false;return true;}
void check(G l,G h){
 if(!cap(l)){++cnt["forced_degree"];return;}
 for(int i=0;i<n;++i)if(pc(l[i])==d)for(int s=h[i]&~l[i];s;s&=s-1){int j=ix(s);h[j]&=~(1<<i);h[i]&=~(1<<j);}
 for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(i!=j && !(h[i]&~(l[j]|(1<<j)|(1<<i)))){++cnt["projection"];return;}
 if(p6(l,h)){++cnt["forced_path"];return;}
 G todo;
 for(int i=0;i<n;++i){
  int certain=full&~(h[i]|(1<<i));
  for(int c:components(h,full&~(l[i]|(1<<i))))if(c&certain){
   if(pc(c)<(k==1?4:10)){++cnt["small_component"];return;}
   todo.push_back(c);
  }
 }
 sort(todo.begin(),todo.end());todo.erase(unique(todo.begin(),todo.end()),todo.end());
 for(int c:todo)if(!escape(l,h,c,k)){++cnt["clearable_component"];return;}
 int best=-1,x=-1,y=-1;
 for(int i=w+1;i<n;++i)for(int s=h[i]&~l[i];s;s&=s-1){int j=ix(s),score=pc(l[i])+pc(l[j]);if(i<j&&score>best){best=score;x=i;y=j;}}
 if(x>=0){++cnt["split"];G a=l;edge(a,x,y);check(a,h);h[x]&=~(1<<y);h[y]&=~(1<<x);check(l,h);return;}
 ++cnt["unrestricted_checks"];
 if(escape(l,l,full,k+1)){
  ++cnt["hard"];printf("H %d %d",stage,seed);for(int s:l)printf(" %d",s);puts("");
 }
}
void mult(int lo,G &ids,G &degree){
 if((int)ids.size()==d){
  ++cnt["cap_pair_profiles"];G ss;for(int i:ids)ss.push_back(S[i]);G l=base(r,ss),h=l;
  for(int i=0;i<d;++i)for(int j=0;j<i;++j){
   int o=pairOpt[ids[i]][ids[j]];if(o&2)edge(h,w+1+i,w+1+j);if(o==2)edge(l,w+1+i,w+1+j);
  }
  check(l,h);return;
 }
 for(int i=lo;i<(int)S.size();++i){
  bool ok=true;for(int j:ids)if(!pairOpt[i][j]){ok=false;break;}if(!ok)continue;
  for(int s=S[i];s;s&=s-1)if(degree[ix(s)]>=d){ok=false;break;}if(!ok)continue;
  for(int s=S[i];s;s&=s-1)++degree[ix(s)];
  ids.push_back(i);mult(i,ids,degree);ids.pop_back();
  for(int s=S[i];s;s&=s-1)--degree[ix(s)];
 }
}
int main(){
 int old=-1;
 auto flush=[](){if(!cnt.empty()){printf("ledger");for(auto&kv:cnt)printf(" %s=%lld",kv.first.c_str(),kv.second);puts("");cnt.clear();}};
 while(scanf("%d%d%d%d%d",&stage,&seed,&w,&d,&k)==5){
  if(old!=stage){flush();old=stage;}++cnt["seeds"];n=w+1+d;full=(1<<n)-1;r.resize(w);for(int&v:r)scanf("%d",&v);
  cs=components(r,(1<<w)-1);S.clear();
  for(int s=1;s<(1<<w);++s){
   if(pc(s)>=d)continue;G a=base(r,{s});if(cap(a)&&!p6(a,a)&&rootok(a))S.push_back(s);
  }
  if(S.empty())continue;++cnt["nonempty_rows"];
  pairOpt.assign(S.size(),G(S.size(),0));
  for(int i=0;i<(int)S.size();++i)for(int j=0;j<=i;++j){
   G a=base(r,{S[i],S[j]});int o=0;for(int e=0;e<2;++e){if(e)edge(a,w+1,w+2);if(cap(a)&&!p6(a,a)&&rootok(a))o|=1<<e;}
   pairOpt[i][j]=pairOpt[j][i]=o;
  }
  G degree,ids;for(int a:r)degree.push_back(pc(a));mult(0,ids,degree);
 }
 flush();
}
'''.replace('#include <map>','#include <map>\n#include <string>')
outer=[
 (682,5509,6666,3349,4520,7697,8064,2131,602,357,106,236,118),
 (1450,4869,7178,2709,4904,7185,8064,4169,2131,1114,613,364,246)]
cases=[(0,i,13,9,2,*r) for i,r in enumerate(outer)]
cases += [(1,i,8,4,1,*b) for i,b in enumerate(seeds)]
data="".join(" ".join(map(str,c))+"\n" for c in cases)
with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"test.cpp")
    with open(path,"w") as f: f.write(src)
    exe=os.path.join(td,"test")
    subprocess.run([shutil.which("c++"),"-O3","-std=c++17",path,"-o",exe],check=True)
    lines=subprocess.check_output([exe],input=data,text=True,timeout=240).splitlines()
reps=[]
for line in lines:
    if line.startswith("ledger"):
        print(line)
        continue
    stage,seed,*a=map(int,line.split()[1:])
    if stage==0: print("CANDIDATE",a)
    g=nx.from_dict_of_lists({i:list(bits(s)) for i,s in enumerate(a)})
    if not any(nx.is_isomorphic(g,h) for _,h in reps):
        reps.append((tuple(a),g))
print("distinct surviving core masks",[a for a,_ in reps])
```
