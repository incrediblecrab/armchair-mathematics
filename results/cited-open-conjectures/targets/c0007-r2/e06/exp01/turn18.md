```python
from itertools import combinations as cb, combinations_with_replacement as cwr
from collections import Counter, defaultdict
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
import subprocess, gzip, json, time
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start=time.monotonic()
dest=Path(mkdtemp(prefix="ap6-root12-join-",dir=".")).resolve()
print("artifacts",dest,flush=True)

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def adj(n,m):
    g=[0]*n
    for k,(i,j) in enumerate(cb(range(n),2)):
        if m>>k&1: g[i]|=1<<j; g[j]|=1<<i
    return tuple(g)

def canon(g):
    def go(cells):
        while True:
            rr=[]
            for s in cells:
                d=defaultdict(int)
                for i in bits(s): d[tuple((g[i]&r).bit_count() for r in cells)]|=1<<i
                rr.extend(d[k] for k in sorted(d))
            if len(rr)==len(cells): break
            cells=rr
        for k,s in enumerate(cells):
            reps=[]
            for i in bits(s):
                if not any(not (g[i]^g[j])&~((1<<i)|(1<<j)) for j in reps): reps.append(i)
            if len(reps)>1:
                return min(go(cells[:k]+[1<<i,s^(1<<i)]+cells[k+1:]) for i in reps)
        o=[i for s in cells for i in bits(s)]
        return sum(1<<k for k,(i,j) in enumerate(cb(o,2)) if g[i]>>j&1)
    return go([(1<<len(g))-1])

bm12=[690332722468341632,690332756827817856,1266793370056771200,
      2399619726634821440,690332756828080000]
bm11=set()
for d in (4,5):
    m=10-d
    for G in nx.graph_atlas_g():
        if len(G)!=m: continue
        G=nx.convert_node_labels_to_integers(G)
        h=tuple(sum(1<<j for j in G[i]) for i in range(m))
        if any(h[i]&h[j] for i,j in G.edges()): continue
        ind=[s for s in range(1<<m) if not any(h[i]&s for i in bits(s))]
        if max(map(int.bit_count,ind))>=5: continue
        for rows in cwr([s for s in ind if s.bit_count()<d],d):
            ne=d+G.number_of_edges()+sum(map(int.bit_count,rows))
            if not 21<=ne<=11*d//2: continue
            if any(h[j].bit_count()+sum(t>>j&1 for t in rows)>d for j in range(m)): continue
            if any(s.bit_count()+sum(not(r&s) for r in rows)>5 for s in ind): continue
            g=[(v<<d)|(1<<10) for v in rows]+[v<<d for v in h]+[(1<<d)-1]
            for i,t in enumerate(rows):
                for j in bits(t): g[d+j]|=1<<i
            bm11.add(canon(tuple(g)))
bm11=sorted(bm11)
assert len(bm11)==863
jobs=[]
for bi,bm in enumerate(bm12):
    g=adj(12,bm); Q=nx.Graph(); Q.add_nodes_from(range(12))
    Q.add_edges_from((i,j) for i,j in cb(range(12),2) if g[i]>>j&1)
    au=list(nx.algorithms.isomorphism.GraphMatcher(Q,Q).isomorphisms_iter())
    for c in range(12):
        for d in bits(g[c]):
            if min(g[c].bit_count(),g[d].bit_count())==5 and min((p[c],p[d]) for p in au)==(c,d):
                jobs.append((bi,c,d)+g)
assert len(jobs)==28

# Two-pass semijoin.  Enumerate T with named x,y and exact blue
# T--U row sums. Index its cover bounds by the *required* U edge
# count, |U_x|, |U_y| and deficit budget. This avoids the 23,926
# separately rooted searches on U. Do not assume U_x or U_y is a star.
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
using namespace std;
using S=array<int,11>; using K=array<int,4>; using Rec=array<long long,5>;
int pc(int v){return __builtin_popcount((unsigned)v);}
int first(int v){return __builtin_ctz((unsigned)v);}
int f(int n){return n>=6?(n-4)*(n-5)/2:0;}
int n,g[12],deg[12],ed,al[4096],nb[4096],cap[12],df[12],red[12],ordr[12],tw[12];
int c,d,bi,passno;
map<S,int> ids;
vector<S> sig;
vector<set<Rec>> trec,urec;
struct Opt {int id,xy,du;};
map<K,vector<Opt>> groups;
void init(){
 ed=0;for(int i=0;i<n;i++){deg[i]=pc(g[i]);ed+=deg[i];}ed/=2;
 for(int t=1;t<(1<<n);t++){
   int u=t&(t-1),i=first(t);al[t]=max(al[u],1+al[u&~g[i]]);nb[t]=nb[u]|g[i];
 }
}
long long pack(){
 long long v=0;for(int i=0;i<n;i++) v|=(long long)cap[i]<<(4*i);return v;
}
bool cover(int s,int zero,int &tau,int &lim){
 int z=s&zero,F=s&nb[z];if(F&z)return false;
 int rest=s&~(F|z);tau=pc(F)+pc(rest)-al[rest];lim=40;
 if(tau==0)return false;
 for(int t=F;t;t&=t-1)lim=min(lim,cap[first(t)]);
 for(int t=s;t;t&=t-1){
  int i=first(t);
  for(int r=(t&(t-1))&g[i];r;r&=r-1)lim=min(lim,cap[i]+cap[first(r)]);
 }
 return true;
}
void T(int pos,int used,int sx,int sy,int zero){
 if(pos==12){
  if(used<60-2*ed)return;
  int tx,ty,lx,ly;
  if(!cover(sx,zero,tx,lx)||!cover(sy,zero,ty,ly))return;
  int Q=0;for(int i=0;i<12;i++)Q+=cap[i];
  S z={used,pc(sx),pc(sy),Q,tx,ty,lx,ly,ed,pc(sx&sy),pc(sx&sy)-al[sx&sy]};
  if(!passno){
   if(!ids.count(z)){ids[z]=sig.size();sig.push_back(z);}
  }else{
   int id=ids.at(z);
   if(!urec[id].empty())trec[id].insert({bi,sx,sy,pack(),0});
  }
  return;
 }
 int i=ordr[pos],j=tw[pos];
 for(int a=0;a<4;a++){
  if(pos==0&&a!=1)continue;if(pos==1&&a!=2)continue;
  for(int delta=0;used+delta<=5;delta++){
   int h=deg[i]-6+pc(a)+delta;
   if(h<0||(pos<2&&(h||delta)))continue;
   if(j>=0&&16*a+delta<16*red[j]+df[j])continue;
   if(!h&&(g[i]&zero&((a&1?sx:0)|(a&2?sy:0))))continue;
   bool ok=true;
   for(int p=0;p<pos;p++){
    int j=ordr[p];if(!(g[i]>>j&1))continue;
    if(h+cap[j]+pc((~(a&red[j]))&3)<2){ok=false;break;}
   }
   if(!ok)continue;
   cap[i]=h;df[i]=delta;red[i]=a;
   T(pos+1,used+delta,sx|((a&1)?1<<i:0),sy|((a&2)?1<<i:0),zero|(!h?1<<i:0));
  }
 }
}
int Ux,Uy,baseh[11]; long long leaves=0;
void U(int pos,int rem,const vector<Opt>& opts){
 if(pos!=11){
  int v=pos;
  for(int delta=max(0,-baseh[v]);delta<=rem;delta++){
   cap[v]=baseh[v]+delta; df[v]=delta; U(pos+1,rem-delta,opts);
  }
  return;
 }
 if(rem)return;
 int zero=0,rt=0;
 for(int i=0;i<11;i++)if(!cap[i]){zero|=1<<i;if(!df[i])rt|=1<<i;}
 if(!(rt&nb[rt]))return;
 int tx,ty,lx,ly;
 if(!cover(Ux,zero,tx,lx)||!cover(Uy,zero,ty,ly))return;
 ++leaves;
 for(auto o:opts){
  auto t=sig[o.id];int xy=o.xy;
  if(t[4]>lx||t[5]>ly||tx>t[6]||ty>t[7])continue;
  if(xy){
   if(t[9]+pc(Ux&Uy)>12)continue;
   bool ok=true;
   for(int s=Ux&Uy;s;s&=s-1){
    int i=first(s);if(cap[i]<t[10]){ok=false;break;}
    for(int r=(s&(s-1))&g[i];r;r&=r-1)if(cap[i]+cap[first(r)]<t[9])ok=false;
   }if(!ok)continue;
  }
  int X[13],h[13];
  for(int i=0;i<11;i++){X[i]=g[i]|(((Ux>>i)&1)<<11)|(((Uy>>i)&1)<<12);h[i]=cap[i];}
  X[11]=Ux|(xy<<12);X[12]=Uy|(xy<<11);h[11]=12-t[1];h[12]=12-t[2];
  // A red pair has at most 12 common red neighbours, a triangle at
  // most 5, and a red four-clique none. Include common vertices in X.
  bool ok=true;
  for(int i=0;i<13&&ok;i++)for(int j=i+1;j<13&&ok;j++)if(X[i]>>j&1){
   int a=X[i]&X[j];if(pc(a)>h[i]+h[j]){ok=false;break;}
   for(int s=a&~((2<<j)-1);s;s&=s-1){
    int k=first(s),b=a&X[k];
    if(pc(b)+max(0,12-h[i]-h[j]-h[k])>5){ok=false;break;}
    for(int r=b&~((2<<k)-1);r;r&=r-1)
     if(h[i]+h[j]+h[k]+h[first(r)]<12)ok=false;
   }
  }
  if(!ok)continue;
  // If X-v has no red triangle, it is a second disjoint 12-side.
  for(int v=0;v<13&&ok;v++){
   bool tri=false;int all=8191^(1<<v);
   for(int s=all;s&&!tri;s&=s-1){
    int i=first(s);for(int r=X[i]&all;r;r&=r-1)if(X[i]&X[first(r)]&all){tri=true;break;}
   }
   if(!tri)ok=false;
  }
  if(ok)urec[o.id].insert({bi,Ux,Uy,pack(),xy});
 }
}
int main(){
 int nj;if(scanf("%d",&nj)!=1)return 1;vector<array<int,15>> jobs(nj);
 for(auto &r:jobs)for(auto &v:r)if(scanf("%d",&v)!=1)return 2;
 for(passno=0;passno<2;passno++){
  for(auto job:jobs){
   n=12;bi=job[0];c=job[1];d=job[2];copy(job.begin()+3,job.end(),g);init();
   ordr[0]=c;ordr[1]=d;int k=2;for(int i=0;i<n;i++)if(i!=c&&i!=d)ordr[k++]=i;
   for(int i=0;i<n;i++){tw[i]=-1;for(int j=2;j<i;j++){
    int a=ordr[i],b=ordr[j];if(!((g[a]^g[b])&~((1<<a)|(1<<b))))tw[i]=b;
   }}
   T(0,0,0,0,0);
  }
  if(passno)break;
  urec.resize(sig.size());trec.resize(sig.size());
  for(int id=0;id<(int)sig.size();id++){
   auto t=sig[id];
   for(int xy=0;xy<=1;xy++)for(int dx=0;t[0]+dx<=5;dx++)
   for(int dy=0;t[0]+dx+dy<=5;dy++)for(int du=0;t[0]+dx+dy+du<=5;du++){
    int D=t[0]+dx+dy+du;if(!(D&1))continue;
    int ux=17-dx-t[1]-xy,uy=17-dy-t[2]-xy;
    if(ux<0||uy<0||ux>11||uy>11||ux-5>t[6]||uy-5>t[7])continue;
    int e2=t[3]+55-ux-uy-du;if((e2&1)||e2<42||e2>54)continue;
    if(e2/2+ux+uy+xy<36||e2/2+ux<28||e2/2+uy<28)continue;
    groups[{e2/2,ux,uy,du}].push_back({id,xy,du});
   }
  }
  int ng;if(scanf("%d",&ng)!=1)return 3;
  for(bi=0;bi<ng;bi++){
   n=11;for(int i=0;i<n;i++)if(scanf("%d",&g[i])!=1)return 4;init();
   for(const auto& item:groups){
    auto k=item.first;if(k[0]!=ed)continue;auto &opts=item.second;
    int mx=0,my=0;for(auto o:opts){mx=max(mx,sig[o.id][6]);my=max(my,sig[o.id][7]);}
    vector<int> xs,ys;
    for(int s=1;s<2048;s++){
     int h=pc(s),tau=h-al[s];if(!tau)continue;
     if(h==k[1]&&tau<=mx)xs.push_back(s);
     if(h==k[2]&&tau<=my)ys.push_back(s);
    }
    for(int x:xs)for(int y:ys){
     int used=0,rt=0;
     for(int i=0;i<n;i++){
      int h=baseh[i]=deg[i]-5+((x>>i)&1)+((y>>i)&1);
      used+=max(0,-h);if(h==0)rt|=1<<i;
     }
     if(used>k[3]||!(rt&nb[rt]))continue;
     Ux=x;Uy=y;U(0,k[3],opts);
    }
   }
  }
 }
 fprintf(stderr,"signature index %zu; budget keys %zu; post-cover U rows %lld\n",sig.size(),groups.size(),leaves);
 for(int i=0;i<(int)sig.size();i++)if(!urec[i].empty()){
  printf("I %d",i);for(int v:sig[i])printf(" %d",v);puts("");
  for(auto p:trec[i]){printf("T");for(auto v:p)printf(" %lld",v);puts("");}
  for(auto p:urec[i]){printf("U");for(auto v:p)printf(" %lld",v);puts("");}
 }
}
'''
(dest/"join.cpp").write_text(cpp)
subprocess.run(["c++","-O3","-std=c++17",str(dest/"join.cpp"),"-o",str(dest/"join")],check=True)
inp=str(len(jobs))+"\n"+"\n".join(" ".join(map(str,j)) for j in jobs)+"\n"+str(len(bm11))+"\n"+\
    "\n".join(" ".join(map(str,adj(11,b))) for b in bm11)+"\n"
p=subprocess.run([str(dest/"join")],input=inp,text=True,capture_output=True,check=True,timeout=210)
print(p.stderr.strip(),flush=True)
(dest/"semijoin.gz").write_bytes(gzip.compress(p.stdout.encode(),mtime=0))
T=defaultdict(list); U=defaultdict(list); sig={}
for line in p.stdout.splitlines():
    typ,*z=line.split(); z=tuple(map(int,z))
    if typ=="I": idx=z[0]; sig[idx]=z[1:]
    else: (T if typ=="T" else U)[idx].append(z)
print("surviving signature buckets",len(sig),"actual pairs before isomorphism",
      sum(len(T[i])*len(U[i]) for i in sig),"bucket data",
      [(v,len(T[i]),len(U[i])) for i,v in sig.items()][:30],flush=True)

# Preserve vertex colours (adjacencies to x,y and exact cut degree)
# when removing isomorphic half records. x and y remain distinguished.
from functools import lru_cache
@lru_cache(None)
def transport(n,bi):
    g=adj(n,(bm11 if n==11 else bm12)[bi]); G=nx.Graph()
    G.add_nodes_from(range(n)); G.add_edges_from((i,j) for i,j in cb(range(n),2) if g[i]>>j&1)
    return [tuple(p[i] for i in range(n)) for p in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
@lru_cache(None)
def normal(n,r):
    bi,x,y,h,xy=r; lab=[(x>>i&1,y>>i&1,h>>(4*i)&15) for i in range(n)]
    o=min(tuple(lab[i] for i in a) for a in transport(n,bi))
    return (bi,sum(v[0]<<i for i,v in enumerate(o)),sum(v[1]<<i for i,v in enumerate(o)),
            sum(v[2]<<(4*i) for i,v in enumerate(o)),xy)
pairs=set()
for idx in sig:
    tt={normal(12,r) for r in T[idx]}; uu={normal(11,r) for r in U[idx]}
    pairs.update((a,b) for a in tt for b in uu)
print("nonisomorphic half-pairs to join",len(pairs),"elapsed",round(time.monotonic()-start,1),flush=True)

def joincnf(t,u):
    P=IDPool(); one=P.id(); C=[[one]]; n=25; V=range(n)
    B=[[-one]*n for _ in V]
    for off,sz,ms,r in ((0,12,bm12,t),(12,11,bm11,u)):
        gi,x,y,h,_=r; g=adj(sz,ms[gi])
        for i,j in cb(range(sz),2): B[off+i][off+j]=B[off+j][off+i]=-one if g[i]>>j&1 else one
        for i in range(sz):
            for v,s in ((23,x),(24,y)): B[v][off+i]=B[off+i][v]=-one if s>>i&1 else one
    B[23][24]=B[24][23]=-one if u[-1] else one
    for i in range(12):
        for j in range(11): B[i][12+j]=B[12+j][i]=P.id()
    for off,sz,other,m,r in [(0,12,12,11,t),(12,11,0,12,u)]:
        for i in range(sz):
            C+=CardEnc.equals(lits=[B[off+i][other+j] for j in range(m)],bound=r[3]>>(4*i)&15,
                              vpool=P,encoding=EncType.seqcounter).clauses
    def add(*ls):
        if one not in ls: C.append([x for x in ls if x!=-one])
    # Inside each triangle-free half at most two vertices of a red K5
    # can occur. Enumerate just the (2,2,1),(1,2,2),(2,1,2) splits.
    for a,b,k in ((2,2,1),(1,2,2),(2,1,2)):
        for p in cb(range(12),a):
            if any(B[i][j]==one for i,j in cb(p,2)): continue
            for q in cb(range(12,23),b):
                if any(B[i][j]==one for i,j in cb(q,2)): continue
                for z in cb((23,24),k):
                    add(*[B[i][j] for i,j in cb(p+q+z,2)])
    return C,P,B,one,add

def order(C,P,B,one,add):
    V=range(25); lt=[[0]*25 for _ in V]
    for i,j in cb(V,2): lt[i][j]=P.id(); lt[j][i]=-lt[i][j]
    for i,j,k in cb(V,3):
        add(-lt[i][j],-lt[j][k],lt[i][k]); add(lt[i][j],lt[j][k],-lt[i][k])
    N=[tuple(j for j in V if i!=j and B[i][j]!=-one) for i in V]
    L={}; S={}
    for i in V:
        for j in N[i]:
            L[i,j]=P.id(); S[i,j]=P.id()
            for a in N[i]:
                if a!=j:
                    add(-B[i][a],-lt[a][j],L[i,j]); add(-B[i][a],-lt[i][a],-lt[a][j],S[i,j])
    for i in V:
        for j in N[i]:
            F=P.id()
            for k in N[i]:
                if k!=j: add(-B[i][k],-lt[j][k],-L[k,i],F)
            for k in N[j]:
                if k!=i: add(-B[i][j],-lt[i][j],-F,-B[j][k],-lt[i][k],-S[k,j])
    return lt

def rup(label,C,proof):
    proof=list(proof or [])
    if not proof or proof[-1].strip()!="0": proof.append("0")
    with Solver(name="g3",bootstrap_with=C) as v:
        adds=0
        for line in proof:
            if line.startswith("d "): continue
            c=list(map(int,line.split())); assert c.pop()==0
            ok,_=v.propagate(assumptions=[-x for x in c]); assert not ok
            v.add_clause(c); adds+=1
    raw=("\n".join(proof)+"\n").encode()
    dim=("p cnf %d %d\n"%(max(abs(x) for c in C for x in c),len(C))+
         "".join(" ".join(map(str,c))+" 0\n" for c in C)).encode()
    for ext,buf in (("drup",raw),("cnf",dim)):
        (dest/(label+"."+ext+".gz")).write_bytes(gzip.compress(buf,compresslevel=1,mtime=0))
    return adds

jobs=sorted(pairs)
raw=json.dumps(jobs,separators=(",",":")).encode()
print("join jobs digest",sha256(raw).hexdigest(),flush=True)
(dest/"join-jobs.json.gz").write_bytes(gzip.compress(raw,mtime=0))
stat=Counter(); adds=Counter(); pending=[]; model=False
for i,(t,u) in enumerate(jobs):
    if time.monotonic()-start>265:
        pending+=list(range(i,len(jobs))); break
    C,P,B,one,add=joincnf(t,u)
    for stage in ("unordered","ordered"):
        if stage=="ordered": lt=order(C,P,B,one,add)
        with Solver(name="g4",bootstrap_with=C,with_proof=True) as q:
            q.conf_budget(3500 if stage=="unordered" else 20000)
            ans=q.solve_limited()
            if ans is False:
                adds[stage]+=rup("%s%d"%(stage,i),C,q.get_proof()); stat[stage]+=1; break
            if stage=="unordered": continue
            if ans is None: pending.append(i); break
            m=set(q.get_model()); V=range(25)
            o=sorted(V,key=lambda i:sum(lt[j][i] in m for j in V if i!=j))
            rr={p for p in cb(V,2) if B[o[p[0]]][o[p[1]]] not in m}
            k=sum(all(p in rr for p in cb(v,2)) for v in cb(V,5))
            ap=sum(all(p not in rr for p in ((a,f),(b,f),(b,e),(c,e),(c,d))) for a,b,c,d,e,f in cb(V,6))
            assert max(sum(i in p for p in rr) for i in V)==17 and k==ap==0
            print("VERIFIED 0/53130 and 0/177100",hex(sum(1<<k for k,p in enumerate(cb(V,2)) if p in rr)),
                  "red edges",len(rr),flush=True); model=True; break
    if model: break
print("rooted 12+11+2 joins",dict(stat),"RUP additions",dict(adds),"model",model,
      "pending",len(pending),pending[:30],"elapsed",round(time.monotonic()-start,1),flush=True)
```
