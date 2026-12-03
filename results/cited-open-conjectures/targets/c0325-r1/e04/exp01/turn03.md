```python
from itertools import combinations
from collections import Counter
from functools import lru_cache
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import numpy as np

# Regenerate the data in this run; files from the previous run are not inputs.
src = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using V=vector<int>;using P=vector<V>;
int cnt(int x){return __builtin_popcount((unsigned)x);}
V canonical(const V& L,P cells,const V& twin){
 for(;;){
  vector<uint64_t> ty;
  for(int e:L){uint64_t t=0;for(auto&c:cells){int k=0;for(int u:c)k+=(e>>u)&1;t=t*16+k;}ty.push_back(t);}
  P q;
  for(auto&c:cells){
   if(c.size()==1){q.push_back(c);continue;}
   map<vector<uint64_t>,V> g;
   for(int u:c){vector<uint64_t>s;for(unsigned i=0;i<L.size();i++)if(L[i]>>u&1)s.push_back(ty[i]);
    sort(s.begin(),s.end());g[s].push_back(u);}
   for(auto&x:g)q.push_back(x.second);
  }
  if(q.size()==cells.size())break;cells.swap(q);
 }
 int t=-1;
 for(unsigned i=0;i<cells.size();i++){
  bool split=false;for(int u:cells[i])if(!(twin[cells[i][0]]>>u&1))split=true;
  if(split&&(t<0||cells[i].size()<cells[t].size()))t=i;
 }
 if(t<0){
  V ord,out;for(auto&c:cells)ord.insert(ord.end(),c.begin(),c.end());
  for(int e:L){int f=0;for(unsigned j=0;j<ord.size();j++)f|=((e>>ord[j])&1)<<j;out.push_back(f);}
  sort(out.begin(),out.end());return out;
 }
 int used=0;V best;bool first=true;
 for(int u:cells[t])if(!(used>>u&1)){
  used|=twin[u];P p=cells;p[t].erase(find(p[t].begin(),p[t].end(),u));p.insert(p.begin()+t,V{u});
  V v=canonical(L,p,twin);if(first||v<best)best=v;first=false;
 }
 return best;
}
V key(V L,int n,bool marked){
 sort(L.begin(),L.end());P p(1);V twin(n);
 for(int u=0;u<n;u++){
  if(marked&&u==n-1)p.push_back(V{u});else p[0].push_back(u);
  twin[u]|=1<<u;
  for(int v=0;v<u;v++){int d=(1<<u)|(1<<v);bool ok=true;
   for(int e:L)if(cnt(d&e)==1&&!binary_search(L.begin(),L.end(),d^e)){ok=false;break;}
   if(ok){twin[u]|=1<<v;twin[v]|=1<<u;}
  }
 }
 return canonical(L,p,twin);
}
V lines(const V& L,int n){
 V f=L;for(int i=0;i<n;i++)for(int j=0;j<i;j++){
  int s=(1<<i)|(1<<j);bool ok=true;for(int e:L)if((e&s)==s){ok=false;break;}if(ok)f.push_back(s);
 }return f;
}
void gen(const V& f,int j,int used,int n,bool mark,V& tmp,set<V>& out){
 V l;for(int e:tmp)if(cnt(e)>2)l.push_back(e);out.insert(key(l,n+1,mark));
 for(int k=j;k<(int)f.size();k++)if(!(f[k]&used)){
  tmp[k]^=1<<n;gen(f,k+1,used|f[k],n,mark,tmp,out);tmp[k]^=1<<n;
 }
}
set<V> extend(const set<V>& db,int n,bool mark){
 set<V> out;for(auto&l:db){auto f=lines(l,n),tmp=f;gen(f,0,0,n,mark,tmp,out);}return out;
}
bool mel(const V& f,int n){
 for(int s=7;s<(1<<n);s++){int m=cnt(s);if(m<3)continue;
  int score=0;bool col=false;for(int e:f){int k=cnt(e&s);if(k==m){col=true;break;}if(k>=2)score+=3-k;}
  if(!col&&score<3)return false;
 }return true;
}
int main(){
 set<V> db{V{}};
 for(int n=2;n<=9;n++){
  if(n>=7)for(auto&l:extend(db,n,true)){
   int o=16-n,p=1<<n;auto f=lines(l,n+1);V d(n);int sec=0;
   for(int e:f)if(!(e&p)){sec++;for(int i=0;i<n;i++)d[i]+=(e>>i)&1;}
   if(sec<o||*max_element(d.begin(),d.end())>o-2||!mel(f,n+1))continue;
   cout<<n;for(int e:l)cout<<" "<<e;cout<<"\n";
  }
  if(n<9)db=extend(db,n,false);
 }
}
'''
with TemporaryDirectory() as td:
    path=Path(td)
    (path/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","s.cpp","-o","s"],cwd=td,check=True)
    data=subprocess.check_output([str(path/"s")],text=True).splitlines()

D={n:[] for n in (7,8,9)}
for row in data:
    n,*rich=map(int,row.split())
    p=1<<n
    fl=rich.copy()
    for i,j in combinations(range(n+1),2):
        s=(1<<i)|(1<<j)
        if all(e&s!=s for e in rich): fl.append(s)
    sec=tuple(sorted((e for e in fl if not e&p),key=lambda e:-e.bit_count()))
    fiber=tuple(sorted(e.bit_count()-1 for e in fl if e&p))
    leng=tuple(e.bit_count() for e in sec)
    deg=tuple(sorted(sum(e>>i&1 for e in sec) for i in range(n)))
    D[n].append(((fiber,leng,deg),sec,tuple(rich)))

@lru_cache(None)
def fit(lengths,caps):
    @lru_cache(None)
    def visit(i,state):
        if i==len(lengths):return all(used for _,used in state)
        if len(lengths)-i<sum(not used for _,used in state):return False
        k=lengths[i]
        for j,(c,u) in enumerate(state):
            if c<k or (j and state[j-1]==state[j]):continue
            t=list(state);t[j]=(c-k,True)
            if visit(i+1,tuple(sorted(t))):return True
        return False
    ans=visit(0,tuple(sorted((c,False) for c in caps)))
    visit.cache_clear()
    return ans

@lru_cache(None)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

for a,b in [(7,9),(8,8)]:
    A,B=[Counter(s[0] for s in D[n]) for n in (a,b)]
    U,V=list(A),list(B)
    counts=np.outer([A[u] for u in U],[B[v] for v in V]).astype(np.int64)
    if a==b:
        counts=np.triu(counts)
        for i,u in enumerate(U):counts[i,i]=A[u]*(A[u]+1)//2
    def totals(profile,flip):
        f,l,d=profile
        T=Counter((k,0,1) for k in f)
        T.update((k,1,0) for k in l)
        T[1,1,0]-=sum(d)
        return Counter({(s,r,g) if flip else (r,s,g):z for (r,s,g),z in T.items()})
    F=[totals(u,False) for u in U]
    G=[totals(v,True) for v in V]
    types=sorted(set().union(*(set(f) for f in F+G)))
    M,N=[np.array([[f[k] for k in types] for f in side],dtype=np.int64) for side in (F,G)]
    keep=(np.add.outer([sum(u[2]) for u in U],[sum(v[2]) for v in V])<=a*b)&(counts>0)
    raw=int(counts[keep].sum())
    for x,y,h in sorted(((x,y,h) for x in range(a+1) for y in range(b+1) for h in (0,1)
                         if x+y+h>=3),key=lambda t:-sum(t)):
        m=x+y+h
        def weight(r,s,g):
            z=0
            for i in range(min(r,x)+1):
                for j in range(min(s,y)+1):
                    for k in range(min(h,g)+1):
                        t=i+j+k
                        if t<2:continue
                        z+=(3-t+(m if t==m else 0))*C(r,i)*C(a-r,x-i)*C(s,j)*C(b-s,y-j)*C(g,k)*C(1-g,h-k)
            return z
        w=np.array([weight(*k) for k in types],dtype=np.int64)
        keep &= np.add.outer(M@w,N@w)>=3*C(a,x)*C(b,y)-a*b*weight(1,1,0)
        if m==a+b+1:full=int(counts[keep].sum())
    avg=int(counts[keep].sum())
    for i,j in zip(*keep.nonzero()):
        u,v=U[i],V[j]
        keep[i,j]=(fit(u[1],tuple(a-d for d in v[2])) and
                   fit(v[1],tuple(b-d for d in u[2])))
    print((a,b),"mixed budget / full Melchior / averaged restriction Melchior / capacity packing:",
          raw,full,avg,int(counts[keep].sum()),"surviving profile pairs",int(keep.sum()),flush=True)
    print("surviving skeletons by side:",
          sum(A[U[i]] for i in range(len(U)) if keep[i,:].any()),
          sum(B[V[j]] for j in range(len(V)) if keep[:,j].any()),flush=True)
```
