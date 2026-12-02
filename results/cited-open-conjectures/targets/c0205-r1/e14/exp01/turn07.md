```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
from hashlib import sha256
import struct
import subprocess
import networkx as nx
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Independent joint test with the four interface arcs left variable.
# The >=3 side bound does NOT need a matching interface. If L={u,x}
# is mixed, the heavy tail u needs all four possible successors: x,
# both separator vertices, and v. Thus u->x is a second heavy arc.
# R already contains all ten nonneighbors of u; the second disjoint
# R would need a further nonneighbor because no head side is a singleton.
# A pure L of size two fails degree four at the other Y. Reverse for R.
#
# Consequently each edge spends 11 units total at its ends, capacity
# 10 at each vertex, at most 9 at a leaf. A tree with m edges and f
# leaves thus has m+f<=10. This applies to ALL four interface types.

X=tuple(range(7)); Y=tuple(range(7,15)); V=X+Y
trees=[(1,0,()),(0,1,())]
for n in range(2,10):
    for T in nx.nonisomorphic_trees(n):
        if n-1+sum(d==1 for _,d in T.degree)>10:continue
        color=nx.bipartite.color(T)
        sides=[[i for i in T if color[i]==j] for j in (0,1)]
        for flip in range(2):
            A,B=sides[flip],sides[1-flip]
            if flip and len(A)==len(B):
                U=T.copy();W=T.copy()
                nx.set_node_attributes(U,color,"c")
                nx.set_node_attributes(W,{i:1-c for i,c in color.items()},"c")
                if nx.is_isomorphic(U,W,node_match=nx.algorithms.isomorphism.categorical_node_match("c",0)):continue
            trees.append((len(A),len(B),tuple((B.index(u),A.index(v)) for u in B for v in A if T.has_edge(u,v))))
forests=[]
for i,j,k in combinations_with_replacement(range(len(trees)),3):
    ts=[trees[q] for q in (i,j,k)]
    if (sum(t[0] for t in ts),sum(t[1] for t in ts))!=(7,8):continue
    ox,oy=0,7;E=[]
    for x,y,es in ts:
        E.extend((u+oy,v+ox) for u,v in es);ox+=x;oy+=y
    forests.append(E)
assert len(forests)==354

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
    int w=v==a[e]?b[e]:a[e];auto& sb=unions(w,e);vector<int> k;++tick;
    for(auto c:dom[e]){
      int own=w>=7?c.r:c.l,up=w>=7?c.l:c.r;
      if(stamp[up]==tick)continue;
      for(int m:sb)if(fits(w,m,own)){k.push_back(up);stamp[up]=tick;break;}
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
      int r=free^l,lx=pc[l&X],ry=pc[r&Y],rx=pc[r&X],ly=pc[l&Y];
      if(pc[l]<3||pc[r]<3)continue;
      // The first group of interface arcs leaves LX, the second enters
      // RY. No arc can belong to both. Class expansion gives the first
      // term in each max, and internal degree slots give the second.
      int left=max(lx?3-sx:0,lx*max(0,rx-3));
      int right=max(ry?1+sx:0,ry*max(0,ly-4));
      // Matching number >=3 among four arcs permits at most one repeated
      // tail incidence and one repeated head incidence.
      if(left+right>4 || left>lx+1 || right>ry+1)continue;
      pats[l>>7][r&X].push_back({(unsigned short)l,(unsigned short)r});
    }
  }
  int n;cin>>n;array<int,4> count={};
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
    if(!ok){count[0]++;continue;}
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
    if(!ok){count[1]++;continue;}
    for(int v=0;v<15&&ok;v++)if(unions(v,12).empty())ok=false;
    if(!ok){count[2]++;continue;}
    count[3]++;cout<<"F "<<id<<"\n";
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
  cout<<"C";for(int a:count)cout<<" "<<a;cout<<"\n";
}
'''
with TemporaryDirectory() as td:
    r=Path(td);(r/"dp.cc").write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3",str(r/"dp.cc"),"-o",str(r/"dp")],check=True)
    data=str(len(forests))+"\n"+"\n".join(" ".join(f"{u} {v}" for u,v in es) for es in forests)
    text=subprocess.run([str(r/"dp")],input=data,text=True,capture_output=True,check=True,timeout=155).stdout
dom={}
for line in text.splitlines():
    z=line.split()
    if z[0]=="F":idx=int(z[1]);dom[idx]=[]
    elif z[0]=="D":dom[idx].append([(m>>15,m&32767) for m in map(int,z[1:])])
    else:print("all-interface forests: degree rejects, individual rejects, packing rejects, survivors:",*z[1:],flush=True)

def members(mask):
    return [i for i in V if mask>>i&1]

def build(E,ds):
    p=IDPool();F=[]
    def card(vs,k,mode):
        F.extend(getattr(CardEnc,mode)(list(vs),bound=k,vpool=p,encoding=EncType.seqcounter).clauses)
    A={(u,v):p.id() for u in V for v in V if u!=v and (u in X or v in Y or (u,v) in E)}
    F.extend([A[e]] for e in E)
    I={(u,v):A[u,v] for u in X for v in Y}
    card(I.values(),4,"equals")
    for s,t in combinations(V,2):
        F.append([a for (u,v),a in I.items() if not {s,t}.intersection((u,v))])
    for i in V:
        card((a for (u,v),a in A.items() if u==i),3 if i in X else 4,"equals")
        card((a for (u,v),a in A.items() if v==i),3 if i in Y else 4,"equals" if i in Y else "atleast")
    cuts=[]
    for e,opts in zip(E,ds):
        L,R=([p.id() for i in V] for side in range(2));cuts.append((L,R))
        # Select a left mask and a right mask supported TOGETHER.
        # Extra true membership variables can only make the constraints harder.
        for arr,ms in ((L,{l for l,r in opts}),(R,{r for l,r in opts})):
            common=32767; tags={}
            for m in sorted(ms):
                z=tags[m]=p.id();common&=m
                F.extend([-z,arr[i]] for i in members(m))
            F.extend([arr[i]] for i in members(common))
            if arr is L: lt=tags
            else:rt=tags
        allowed={l:[] for l in lt}
        for l,r in opts:allowed[l].append(rt[r])
        F.append(list(lt.values()))
        F.extend([-lt[l],*rs] for l,rs in allowed.items())
        for (u,v),a in A.items():
            if (u,v)!=e:F.append([-L[u],-R[v],-a])
    for i,j in combinations(range(12),2):
        for end in (0,1):
            if E[i][end]==E[j][end]:
                F.extend([-cuts[i][1-end][v],-cuts[j][1-end][v]] for v in V)
    return F,A

def check(rows,E):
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
            f=32767^sum(1<<i for i in st);u=(f&-f).bit_length()-1
            for rs,back in ((rows,False),(rev,True)):
                l=reach(rs,u,f)
                if l!=f:bad.add((f^l,l) if back else (l,f^l))
    if bad:return sorted(bad),None
    cert={}
    for u,v in E:
        dr=rows[:];dr[u]^=1<<v
        for st in combinations(sorted(set(V)-{u,v}),2):
            if not reach(dr,u,32767^sum(1<<i for i in st))>>v&1:cert[u,v]=st;break
    assert len(cert)==12 and all((rows[i].bit_count()==3)!=(rev[i].bit_count()==3) for i in V)
    return [],cert

def verify_rup(formula,proof):
    n=0
    with Solver(name="m22",bootstrap_with=formula) as v:
        for line in proof:
            if line.startswith("d"):continue
            xs=list(map(int,line.split()))
            assert xs and xs[-1]==0
            c=xs[:-1]
            if v.propagate(assumptions=[-z for z in c])[0]:
                return False,n
            n+=1
            if c:v.add_clause(c)
            else:return True,n
        return not v.propagate()[0],n

digest=sha256();stats=Counter()
for idx,ds in sorted(dom.items(),key=lambda z:sum(map(len,z[1]))):
    E=forests[idx]
    F,A=build(E,ds);extra=0
    with Solver(name="g4",bootstrap_with=F,with_proof=True) as ss:
        while True:
            ss.conf_budget(180000)
            yes=ss.solve_limited()
            if yes is None:
                stats["unknown"]+=1;print("unknown",idx,flush=True);break
            if yes:
                m=set(ss.get_model())
                rows=[sum(1<<v for (u,v),a in A.items() if u==i and a in m) for i in V]
                bad,cert=check(rows,E)
                if not bad:
                    print("COUNTEREXAMPLE:",rows,"121 deletions",cert,flush=True);raise SystemExit
                for l,r in bad:
                    c=[a for (u,v),a in A.items() if l>>u&1 and r>>v&1]
                    F.append(c);ss.add_clause(c);extra+=1
                continue
            proof=ss.get_proof() or []
            valid,n=verify_rup(F,proof)
            stats["unsat"]+=1;stats["verified"]+=int(valid);stats["checked additions"]+=n
            stats["connectivity cuts"]+=extra
            for c in F:digest.update(struct.pack("<"+"i"*(len(c)+1),*c,0))
            digest.update(b"proof\0"+("\n".join(proof)).encode()+b"\0")
            print("joint",idx,"domain sizes",list(map(len,ds)),"clauses",len(F),"extra",extra,
                  "UNSAT; RUP verified/additions",valid,n,flush=True)
            break
print("all four interfaces together:",dict(stats),"formula/proof digest",digest.hexdigest(),flush=True)
```
