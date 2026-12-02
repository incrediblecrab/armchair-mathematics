```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess, hashlib
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Regenerate every forest, then compute BOTH directional tree messages.
# Retain a cut precisely when it extends throughout its heavy tree under
# the disjointness and internal-nonneighbor-capacity tests.
types=[(1,0,()),(0,1,())]
for n in range(2,10):
    for T in nx.nonisomorphic_trees(n):
        if n-1+sum(d==1 for i,d in T.degree)>10:continue
        color=nx.bipartite.color(T)
        sides=[[i for i in T if color[i]==j] for j in (0,1)]
        def mirror():
            U=T.copy();W=T.copy()
            nx.set_node_attributes(U,color,"c")
            nx.set_node_attributes(W,{i:1-c for i,c in color.items()},"c")
            return nx.is_isomorphic(U,W,node_match=nx.algorithms.isomorphism.categorical_node_match("c",0))
        for flip in range(2):
            A,B=sides[flip],sides[1-flip]
            if flip and len(A)==len(B) and mirror():continue
            types.append((len(A),len(B),tuple((B.index(u),A.index(v)) for u in B for v in A if T.has_edge(u,v))))
forests=[]
for i,j,k in combinations_with_replacement(range(len(types)),3):
    ts=[types[q] for q in (i,j,k)]
    if (sum(t[0] for t in ts),sum(t[1] for t in ts))!=(7,8):continue
    ox,oy=0,7;E=[]
    for x,y,es in ts:
        E.extend((u+oy,v+ox) for u,v in es);ox+=x;oy+=y
    forests.append(E)

cpp=r'''
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
using namespace std;
constexpr int X=127,Y=32640,V=32767;
int pc[32768],a[12],b[12],d[15],H[8],pred[7],sub[256],dup_[256],dx[128],dy[256];
struct Cut {unsigned short l,r;};
vector<Cut> pats[256][128],dom[12];
vector<int> adj[15],mem[15][13];
bool cached[15][13];
int stamp[32768],tick;
void minimal(vector<int>& v){
  ++tick;vector<int>w;
  sort(v.begin(),v.end(),[](int a,int b){return pc[a]!=pc[b]?pc[a]<pc[b]:a<b;});
  for(int m:v){if(stamp[m]==tick)continue;stamp[m]=tick;
    bool ok=true;for(int u:w)if((m&u)==u){ok=false;break;}if(ok)w.push_back(m);}
  v.swap(w);
}
bool fits(int v,int m,int n){return !(m&n)&&pc[(m|n)&(v>=7?Y:X)]<=(v>=7?3:2)+d[v];}
const vector<int>& unions(int v,int par){
  auto& ans=mem[v][par];if(cached[v][par])return ans;cached[v][par]=true;
  vector<vector<int>>kids;
  for(int e:adj[v])if(e!=par){
    int w=v==a[e]?b[e]:a[e];auto& sub=unions(w,e);vector<int> k;++tick;
    for(auto c:dom[e]){
      int own=w>=7?c.r:c.l,up=w>=7?c.l:c.r;
      if(stamp[up]==tick)continue;
      for(int m:sub)if(fits(w,m,own)){k.push_back(up);stamp[up]=tick;break;}
    }
    if(k.empty())return ans;
    minimal(k);kids.push_back(move(k));
  }
  sort(kids.begin(),kids.end(),[](auto&x,auto&y){return x.size()<y.size();});ans={0};
  for(auto& k:kids){
    vector<int>w;++tick;
    for(int m:ans)for(int n:k)if(fits(v,m,n)&&stamp[m|n]!=tick){w.push_back(m|n);stamp[m|n]=tick;}
    minimal(w);ans.swap(w);if(ans.empty())break;
  }
  return ans;
}
int main(){
  for(int m=1;m<=V;++m)pc[m]=pc[m>>1]+(m&1);
  for(int i=0;i<15;i++)for(int j=0;j<i;j++){
    int S=(1<<i)|(1<<j),sx=pc[S&X],free=V^S;
    for(int l=free;l;l=(l-1)&free){
      int r=free^l,lx=pc[l&X],ry=pc[r&Y];
      if(pc[l]<3||pc[r]<3)continue;
      if(lx&&ry&&(lx<3-sx||ry<1+sx))continue;
      if((lx&&pc[X&r]>4)||(ry&&pc[Y&l]>5))continue;
      pats[l>>7][r&X].push_back({(unsigned short)l,(unsigned short)r});
    }
  }
  int n;cin>>n;
  for(int id=0;id<n;++id){
    fill(d,d+15,0);fill(H,H+8,0);fill(pred,pred+7,0);
    for(auto&z:adj)z.clear();for(auto&z:dom)z.clear();
    for(int i=0;i<15;i++)for(int j=0;j<13;j++){cached[i][j]=false;mem[i][j].clear();}
    int ed[8][7];
    for(int e=0;e<12;++e){int u,v;cin>>u>>v;a[e]=u;b[e]=v;ed[u-7][v]=e;
      H[u-7]|=1<<v;pred[v]|=1<<(u-7);++d[u];++d[v];adj[u].push_back(e);adj[v].push_back(e);}
    bool ok=true;
    for(int i=0;i<15;i++)if(d[i]>(i>=7?4:5))ok=false;
    for(int e=0;e<12;e++)if(d[a[e]]+d[b[e]]>6)ok=false;
    if(!ok)continue;
    dx[0]=dy[0]=99;
    for(int m=1;m<128;m++)dx[m]=min(dx[m&(m-1)],d[__builtin_ctz(m)]);
    for(int m=1;m<256;m++){
      int h=H[__builtin_ctz(m)],pr=m&(m-1);
      sub[m]=sub[pr]|h;dup_[m]=dup_[pr]|(sub[pr]&h);dy[m]=min(dy[pr],d[7+__builtin_ctz(m)]);
    }
    for(int ly=1;ly<256;ly++)for(int rx=1;rx<128;rx++){
      int hit=sub[ly]&rx;
      if(!hit||(hit&(hit-1))||(dup_[ly]&rx))continue;
      int v=__builtin_ctz(hit),u=__builtin_ctz(pred[v]&ly),e=ed[u][v];
      for(auto c:pats[ly][rx]){
        if(pc[c.r]-1+2*(d[7+u]-1)>10||pc[c.l]-1+2*(d[v]-1)>10)continue;
        if(pc[c.l&X]>2+dx[rx]||pc[c.r&Y]>3+dy[ly])continue;
        dom[e].push_back(c);
      }
    }
    for(int e=0;e<12;e++)if(dom[e].empty())ok=false;
    if(!ok)continue;
    for(int v=0;v<15&&ok;v++)if(unions(v,12).empty())ok=false;
    if(!ok)continue;
    cout<<"F "<<id<<"\n";
    for(int e=0;e<12;e++){
      auto& left=unions(a[e],e);auto& right=unions(b[e],e);cout<<"D";
      for(auto c:dom[e]){
        if(none_of(left.begin(),left.end(),[&](int m){return fits(a[e],m,c.r);}))continue;
        if(none_of(right.begin(),right.end(),[&](int m){return fits(b[e],m,c.l);}))continue;
        cout<<" "<<(((int)c.l<<15)|c.r);
      }
      cout<<"\n";
    }
  }
}
'''
with TemporaryDirectory() as td:
    r=Path(td);(r/"dp.cc").write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3",str(r/"dp.cc"),"-o",str(r/"dp")],check=True)
    data=str(len(forests))+"\n"+"\n".join(" ".join(f"{u} {v}" for u,v in es) for es in forests)
    text=subprocess.run([str(r/"dp")],input=data,text=True,capture_output=True,check=True,timeout=140).stdout
domains={}
for line in text.splitlines():
    z=line.split()
    if z[0]=="F":idx=int(z[1]);domains[idx]=[]
    else:domains[idx].append([(m>>15,m&32767) for m in map(int,z[1:])])
print("forests:",len(forests),"surviving:",len(domains),flush=True)
for idx,ds in domains.items():
    print(idx,forests[idx],"supported cuts",list(map(len,ds)),flush=True)

X=tuple(range(7));Y=tuple(range(7,15));V=X+Y
def check(rows):
    full=32767
    def reach(rs,u,f):
        seen=front=1<<u
        while front:
            b=front&-front;front^=b
            more=rs[b.bit_length()-1]&f&~seen;front|=more;seen|=more
        return seen
    rev=[sum(1<<u for u in V if rows[u]>>v&1) for v in V]
    bad=set()
    for q in range(3):
        for st in combinations(V,q):
            f=full^sum(1<<i for i in st);u=(f&-f).bit_length()-1
            for rs,back in ((rows,False),(rev,True)):
                l=reach(rs,u,f)
                if l!=f:bad.add((f^l,l) if back else (l,f^l))
    if bad:return sorted(bad),None
    cert={}
    for u in Y:
        for v in X:
            if rows[u]>>v&1:
                dr=rows[:];dr[u]^=1<<v
                for st in combinations(sorted(set(V)-{u,v}),2):
                    if not reach(dr,u,full^sum(1<<i for i in st))>>v&1:cert[u,v]=st;break
    assert len(cert)==12 and all((rows[i].bit_count()==3)!=(rev[i].bit_count()==3) for i in V)
    return [],cert

def test(E,ds):
    p=IDPool();F=[]
    def card(vs,k,mode):
        F.extend(getattr(CardEnc,mode)(list(vs),bound=k,vpool=p,encoding=EncType.seqcounter).clauses)
    A={(u,v):p.id() for u in V for v in V if u!=v and (u in X or v in Y or (u,v) in E)}
    F.extend([A[e]] for e in E)
    I={(u,v):A[u,v] for u in X for v in Y}
    for u in X:card([I[u,v] for v in Y],1,"atmost")
    for v in Y:card([I[u,v] for u in X],1,"atmost")
    card(I.values(),4,"equals")
    for i in V:
        card((a for (u,v),a in A.items() if u==i),3 if i in X else 4,"equals")
        card((a for (u,v),a in A.items() if v==i),3 if i in Y else 4,"equals" if i in Y else "atleast")
    cuts=[]
    for e,opts in zip(E,ds):
        L,R=([p.id() for i in V] for side in range(2));cuts.append((L,R))
        # Clause-selector representation is exact: each enabled selector
        # forces both masks, and every heavy arc must enable at least one.
        tags=[]
        for l,r in opts:
            t=p.id();tags.append(t)
            for i in V:
                F.append([-t,L[i] if l>>i&1 else -L[i]])
                F.append([-t,R[i] if r>>i&1 else -R[i]])
        F.append(tags)
        for (u,v),a in A.items():
            if (u,v)!=e:F.append([-L[u],-R[v],-a])
    for i,j in combinations(range(12),2):
        for end in (0,1):
            if E[i][end]==E[j][end]:
                F.extend([-cuts[i][1-end][v],-cuts[j][1-end][v]] for v in V)
    # Constructive expansion for each class separately, via lazy cuts
    # only if the positive SAT model fails an actual deletion test.
    extra=0;t0=monotonic()
    with Solver(name="g4",bootstrap_with=F,with_proof=True) as s:
        while True:
            s.conf_budget(180000)
            ok=s.solve_limited()
            if ok is None:return ("UNKNOWN",len(F),extra,round(monotonic()-t0,2))
            if not ok:
                pr=s.get_proof() or []
                return ("UNSAT",len(F),extra,len(pr),hashlib.sha256("\n".join(pr).encode()).hexdigest(),
                        round(monotonic()-t0,2))
            m=set(s.get_model())
            rows=[sum(1<<v for (u,v),a in A.items() if u==i and a in m) for i in V]
            bad,cert=check(rows)
            if not bad:return ("COUNTEREXAMPLE",rows,121,cert)
            for l,r in bad:
                s.add_clause([a for (u,v),a in A.items() if l>>u&1 and r>>v&1]);extra+=1
for idx,ds in sorted(domains.items(),key=lambda z:sum(map(len,z[1]))):
    print("joint",idx,test(forests[idx],ds),flush=True)
```
