```python
from itertools import combinations as C, permutations
from collections import Counter
from functools import lru_cache
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
import ctypes as ct, subprocess, shutil
from pysat.solvers import Solver

def pts(m): return tuple(i for i in range(m.bit_length()) if m>>i&1)
def mask(xs): return sum(1<<i for i in xs)
def complete(G,A):
    G=list(G); A=list(A); G.extend(1<<i for i in pts(511^sum(G)))
    for i,j in C(range(9),2):
        x=(1<<i)|(1<<j)
        if not any(x&q==x for q in G+A): A.append(x)
    return tuple(sorted(G)),tuple(sorted(A))
short={4658:((7,504),()),5161:((66,129),(11,21,38,504)),5164:((504,),(11,21,38)),
       9037:((10,36,65),(13,22,504)),9038:((36,66,129),(13,22,504)),
       9039:((504,),(13,22)),9040:((3,504),(13,22)),13300:((18,33),(15,504)),
       13301:((20,34,65),(15,504)),13302:((504,),(15,)),
       13975:((496,),(19,37,73,142)),41164:((20,34,65),(271,496)),41165:((24,36,66,129),(271,496))}
D={i:complete(*z) for i,z in short.items()}
pairs=[(13975,41165),(4658,5164),(4658,13302),(5164,13302),(9040,13302),
       (13302,9037),(13302,9038),(13302,13302),(5164,9040),(9040,5161),(9040,9037),
       (9040,9038),(9040,9040),(9040,13300),(9040,13301),(9040,41164),(5164,5164),
       (5164,9037),(5164,9038),(5164,13301),(5164,41164),(9039,13301)]
@lru_cache(None)
def aut(S):
    from itertools import product
    from collections import defaultdict
    G,A=S; n=sum(g.bit_count() for g in G); cells=defaultdict(list)
    for i in range(n):
        cells[next(g.bit_count() for g in G if g>>i&1),tuple(sorted(a.bit_count() for a in A if a>>i&1))].append(i)
    cells=list(cells.values()); ans=[]
    for blocks in product(*(permutations(c) for c in cells)):
        p=list(range(n))
        for c,b in zip(cells,blocks):
            for i,j in zip(c,b): p[i]=j
        def image(q): return mask(p[i] for i in pts(q))
        if all(image(g) in G for g in G) and all(image(a) in A for a in A): ans.append(tuple(p))
    return ans
@lru_cache(None)
def templates(S):
    G,A=S; n=sum(g.bit_count() for g in G); M=len(A); f=[]; nv=0
    cg={i:h for h,g in enumerate(G) for i in pts(g)}
    ix={(i,j):h for h,a in enumerate(A) for i in pts(a) for j in pts(a) if i!=j}
    def var():
        nonlocal nv
        nv+=1; return nv
    def order(n):
        o={}
        for i,j in C(range(n),2):
            v=var();o[i,j]=v;o[j,i]=-v
        for i,j,k in C(range(n),3):
            u,v,w=o[i,j],o[j,k],o[k,i];f.extend(((u,v,w),(-u,-v,-w)))
        return o
    O=order(len(G));T=order(M);Y={};side={}
    for g in G:
        pp=pts(g)
        for (i,j),v in order(len(pp)).items():Y[pp[i],pp[j]]=v
    cut=max(range(len(G)),key=lambda i:G[i].bit_count())
    f.extend((O[cut,k],) for k in range(len(G)) if k!=cut)
    aa=[p for p in aut(S) if all(G[cut]>>p[i]&1 for i in pts(G[cut]))]
    for i in range(n):
        for j in {p[i] for p in aa}-{i}: f.append(((-Y[i,j] if cg[i]==cg[j] else O[cg[i],cg[j]]),))
        aa=[p for p in aa if p[i]==i]
    for e,a in enumerate(A):
        for k in range(n):
            if a>>k&1: continue
            v=side[e,k]=var()
            for i in pts(a):
                if cg[i]==cg[k]:
                    z=Y[i,k];f.extend(((-v,z),(v,-z)))
                else:
                    z=O[cg[i],cg[k]];w=T[ix[i,k],e]
                    f.extend(((-z,-v,w),(-z,v,-w),(z,-v,-w),(z,v,w)))
    keep=sorted({abs(v) for dic in (O,Y,side) for v in dic.values()}); out=[]
    with Solver(name='g4',bootstrap_with=f) as s:
        while s.solve():
            m=set(s.get_model())
            gs=sorted(range(len(G)),key=lambda i:sum(O[j,i] in m for j in range(len(G)) if j!=i))
            Q=[(a,mask(i for i in range(n) if not a>>i&1 and side[e,i] not in m)) for e,a in enumerate(A)]
            rows=[]
            for i in range(n):
                es=sorted((e for e,a in enumerate(A) if a>>i&1),key=lambda e:sum(T[d,e] in m for d in range(M) if d!=e))
                below=mask(k for k in range(n) if k!=i and (Y[k,i] in m if cg[i]==cg[k] else O[cg[i],cg[k]] in m))
                row=[]
                for e in es:
                    row.extend((len(Q),e));Q.append((1<<i,below))
                    assert below&~A[e]==Q[e][1]
                    below^=A[e]^(1<<i)
                row.append(len(Q));Q.append((1<<i,below));rows.append(tuple(row))
            out.append((tuple(G[h] for h in gs),tuple(Q),tuple(rows)))
            s.add_clause([-v if v in m else v for v in keep])
    return out

@lru_cache(1024)
def paths(t,cap,unsafe):
    from collections import defaultdict
    G,Q,rows=t;n=len(rows);M=sum(q.bit_count()>1 for q,b in Q)
    pos={(i,e):k for i,row in enumerate(rows) for k,e in enumerate(row)}
    pi=[]
    for s in range(1,len(G)+1):
        above=sum(G[s:]); lookup=defaultdict(list)
        for u,(q,b) in enumerate(Q):lookup[(above^b)&~q].append((u,q))
        rank=[-1]*n
        def dfs(state,own,cost,edges):
            if state==(1<<n)-1:
                if own or not unsafe: pi.append((s,sum(G[:s]),own,cost,*rank,len(edges),*edges))
                return
            for u,q in lookup[state]:
                nc=cost+(q.bit_count() if u<M else 0)
                if nc>cap:continue
                for i in pts(q):rank[i]=pos[i,u]
                dfs(state|q,own|(1<<u) if u<M else own,nc,edges if u<M else edges+(u-M,))
        dfs(0,0,0,())
    return pi

cpp=r'''
#include <algorithm>
#include <vector>
#include <cstdint>
#include <cstring>
using U=uint64_t;
inline int ix(U a){return __builtin_ctzll(a);}
inline int pc(U a){return __builtin_popcountll(a);}
struct Path{int s,sm,own,cost,r[9],len,edge[9];U edges=0;};
struct Rel{U inc=0,dec=0;bool par=false;};
struct Sch{int p,dir,e[9];}; // e[h] is the crossing with family rank h
struct State{U dom[9][24];int used,who[32],picked[9],dirs[9];};
struct Eng{
 int n,m,K,E,F,H,P,W,ns,unsafe,own[64],below[64],flat[32],deg[9]{},cg[9],ij[9][9],full,allfam;
 std::vector<int> ext;std::vector<std::vector<int>> maps;std::vector<Path> path;
 std::vector<Rel> rel;std::vector<U> supports,ascending;
 std::vector<Sch> sch[10][9];int fam[9];long long nodes=0,lim;int signal=0;
 Rel&R(int p,int q){return rel[p*P+q];}
 U* sup(int p,int d,int e){return &supports[((p*2+d)*H+e)*W];}
 bool tick(){if(++nodes>lim)signal=-1;return !signal;}
 void fillfam(int h,int prev,State &z,int redowned){
  if(!tick())return;
  if(h==K){if(z.used==full&&(!unsafe||redowned==(1<<n)-1))signal=1;return;}
  for(int k=0;k<W&&!signal;k++){
   U w=z.dom[h][k];if(prev>=0)w&=ascending[prev*W+k];
   for(;w&&!signal;w&=w-1){
    int q=k*64+ix(w);if(path[q].own&z.used)continue;
    int a=z.used;z.used|=path[q].own;fillfam(h+1,q,z,redowned);z.used=a;
   }
  }
 }
 void freeflats(int f,State&z,int redowned,int used[9]){
  if(!tick())return;
  for(;f<F&&z.who[f]>=0;f++);
  if(f==F){fillfam(0,-1,z,redowned);return;}
  U w=~U(0);
  for(int j:ext)if(flat[f]>>j&1){
   int p=z.picked[j];w&=path[p].edges;
   for(int i:ext)if(i<j&&(flat[f]>>i&1)){auto&r=R(z.picked[i],p);w&=r.inc|r.dec;}
  }
  for(;w&&!signal;w&=w-1){
   int a=own[ix(w)];if(used[a]&flat[f])continue;used[a]^=flat[f];
   freeflats(f+1,z,redowned|(1<<a),used);used[a]^=flat[f];
  }
 }
 void outside(int l,int slot,State &old){
  if(!tick())return;
  if(l==(int)ext.size()){
   int covered=0,used[9]{};
   for(int f=0;f<F;f++)if(old.who[f]>=0){
    int j=own[old.who[f]];if(used[j]&flat[f])return;used[j]|=flat[f];covered|=1<<j;
   }
   freeflats(0,old,covered,used);return;
  }
  int j=ext[l];
  for(auto &b:sch[slot][j]){
   int p=b.p;if(path[p].own&old.used)continue;
   bool ok=true;
   for(int d=0;d<l;d++){
    int i=ext[d],q=old.picked[i];auto&r=R(p,q);
    if(cg[i]==cg[j]){if(old.dirs[i]!=b.dir||!(r.par||R(q,p).par)){ok=false;break;}}
    else{
     U e=old.who[ij[i][j]]<0?~U(0):U(1)<<old.who[ij[i][j]];
     if(!((r.inc|r.dec)&e)){ok=false;break;}
    }
   }
   if(!ok)continue;
   for(int h=0;h<K;h++){
    int w=old.who[ij[j][fam[h]]];if(w>=0&&w!=b.e[h]){ok=false;break;}
   }
   if(!ok)continue;
   State z=old;z.used|=path[p].own;z.picked[j]=p;z.dirs[j]=b.dir;
   for(int h=0;h<K;h++){
    int e=b.e[h];z.who[ij[j][fam[h]]]=e;
    U *v=sup(p,b.dir,e),nz=0;
    for(int k=0;k<W;k++)nz|=(z.dom[h][k]&=v[k]);
    if(!nz){ok=false;break;}
   }
   if(ok){outside(l+1,slot,z);if(signal)return;}
  }
 }
 void run(const int*x,int uns,long long budget){
  lim=budget;unsafe=uns;n=*x++;m=*x++;K=*x++;E=*x++;F=*x++;H=*x++;P=*x++;ns=*x++;W=(P+63)/64;
  if(n>9||m>9||F>31||E>=31||H>64||W>24){signal=-2;return;}if(!P)return;full=(1<<E)-1;
  for(int e=0;e<H;e++){own[e]=*x++;below[e]=*x++;}
  for(int f=0;f<F;f++){flat[f]=*x++;for(int i=0;i<m;i++)if(flat[f]>>i&1){
   deg[i]++;for(int j=0;j<m;j++)if(flat[f]>>j&1)ij[i][j]=f;}}
  for(int i=0;i<m;i++){cg[i]=*x++;if(cg[i])ext.push_back(i);}
  int nm=*x++;for(int k=0;k<nm;k++){maps.emplace_back(x,x+K);x+=K;}
  for(int i=0;i<P;i++){
   Path p{};p.s=*x++;p.sm=*x++;p.own=*x++;p.cost=*x++;
   for(int j=0;j<n;j++)p.r[j]=*x++;
   p.len=*x++;for(int j=0;j<p.len;j++){p.edge[j]=*x++;p.edges|=U(1)<<p.edge[j];}path.push_back(p);
  }
  rel.resize(P*P);supports.resize(P*2*H*W);ascending.resize(P*W);
  for(int p=0;p<P;p++)for(int q=p;q<P;q++){
   auto&a=path[p],&b=path[q];if(a.own&b.own)continue;
   int gt=0,lt=0;for(int i=0;i<n;i++){gt|=(a.r[i]<b.r[i])<<i;lt|=(a.r[i]>b.r[i])<<i;}
   if(a.s==b.s){
    if(!((gt&a.sm)|(lt&~a.sm))){R(p,q).par=true;ascending[p*W+q/64]|=U(1)<<(q%64);}
    if(!((lt&a.sm)|(gt&~a.sm))){R(q,p).par=true;ascending[q*W+p/64]|=U(1)<<(p%64);}
   }
   for(U w=a.edges&b.edges;w;w&=w-1){
    int e=ix(w),pat=a.sm^b.sm^below[e];U bit=U(1)<<e;
    if(a.s<=b.s && !((gt&~pat)|(lt&pat))){
     R(p,q).inc|=bit;R(q,p).dec|=bit;sup(p,0,e)[q/64]|=U(1)<<(q%64);sup(q,1,e)[p/64]|=U(1)<<(p%64);
    }
    if(a.s>=b.s && !((lt&~pat)|(gt&pat))){
     R(p,q).dec|=bit;R(q,p).inc|=bit;sup(p,1,e)[q/64]|=U(1)<<(q%64);sup(q,0,e)[p/64]|=U(1)<<(p%64);
    }
   }
  }
  for(int slot=1;slot<=ns&&!signal;slot++){
   U ins[24]{};for(int q=0;q<P;q++)if(path[q].s==slot)ins[q/64]|=U(1)<<(q%64);
   for(int j:ext)for(int p=0;p<P;p++){auto&a=path[p];if(a.cost+deg[j]>n)continue;
    for(int d=0;d<2;d++){
     if((!d&&slot<a.s)||(d&&slot>a.s))continue;
     int allowed=0;
     for(int i=0;i<a.len;i++){auto*v=sup(p,d,a.edge[i]);for(int k=0;k<W;k++)if(v[k]&ins[k]){allowed|=1<<i;break;}}
     for(int h=allowed;h;h=(h-1)&allowed)if(pc(h)==K){
      Sch b{};b.p=p;b.dir=d;int l=0;
      for(int i=0;i<a.len;i++)if(h>>i&1){b.e[d?l:K-1-l]=a.edge[i];l++;}
      sch[slot][j].push_back(b);
     }
    }
   }
   std::sort(ext.begin(),ext.end(),[&](int a,int b){return sch[slot][a].size()<sch[slot][b].size();});
   if(sch[slot][ext[0]].empty())continue;
   for(auto &mp:maps){
    State z{};std::fill(z.who,z.who+F,-1);
    for(int h=0;h<K;h++){
     fam[h]=mp[h];for(int q=0;q<P;q++)if(path[q].s==slot&&path[q].cost+deg[fam[h]]<=n)z.dom[h][q/64]|=U(1)<<(q%64);
    }
    outside(0,slot,z);if(signal)return;
   }
  }
 }
};
extern "C" int run(const int*x,int uns,long long budget,long long*nn){Eng e{};e.run(x,uns,budget);*nn=e.nodes;return e.signal;}
'''
tmp=TemporaryDirectory(); dr=Path(tmp.name)
(dr/"out.cpp").write_text(cpp)
subprocess.run([shutil.which("c++") or "g++","-std=c++14","-O3","-shared","-fPIC",str(dr/"out.cpp"),"-o",str(dr/"out.so")],check=True)
I=ct.c_int; LL=ct.c_longlong; fn=ct.CDLL(str(dr/"out.so")).run
fn.argtypes=[ct.POINTER(I),I,LL,ct.POINTER(LL)]
@lru_cache(None)
def prep(S):
    G,A=S; g=max(G,key=int.bit_count); groups=(g,)+tuple(x for x in G if x!=g)
    fam=pts(g); aa=[t for t in aut(S) if all(g>>t[i]&1 for i in fam)]
    seen=set(); maps=[]
    for o in permutations(fam):
        if o in seen:continue
        maps.append(o); seen.update(tuple(p[i] for i in o) for p in aa)
    n=sum(x.bit_count() for x in G)
    return (*A,*(next(h for h,x in enumerate(groups) if x>>j&1) for j in range(n)),
            len(maps),*(j for o in maps for j in o))
def test(t,S,budget,unsafe=True):
    G,Q,rows=t; n=len(rows); H,B=S; m=sum(x.bit_count() for x in H); M=sum(q.bit_count()>1 for q,b in Q)
    cap=n-min(sum(q>>j&1 for q in B) for j in range(m))
    pp=paths(t,cap,unsafe)
    words=[n,m,max(x.bit_count() for x in H),M,len(B),len(Q)-M,len(pp),len(G)]
    words.extend(x for q,b in Q[M:] for x in (pts(q)[0],b))
    words.extend(prep(S)); words.extend(x for p in pp for x in p)
    nn=LL(); return fn((I*len(words))(*words),unsafe,budget,ct.byref(nn)),nn.value
def st(P):
    p=(1,0,0)
    def det(a,b,c):
        return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
    G={mask(i for i,x in enumerate(P) if not det(p,q,x)) for q in P}
    A={mask(i for i,x in enumerate(P) if not det(q,r,x)) for q,r in C(P,2) if det(p,q,r)}
    return tuple(sorted(G)),tuple(sorted(A))
ctrl=(st([(-1,0,1),(1,0,1),(0,-1,1),(0,0,1),(0,1,1)]),st([(0,1,0),(-1,-2,1),(-1,2,1),(1,-2,1),(1,2,1)]))
for S,Z in (ctrl,ctrl[::-1]):
    assert any(test(t,Z,3000000,False)[0]==1 for t in templates(S))
print("Both exact controls passed labelled parallel-family schedules.",flush=True)
start=monotonic(); jobs={}
for a,b in pairs:
    choices=[(r,z) for r,z in sorted({(a,b),(b,a)}) if max(g.bit_count() for g in D[z][0])>=5]
    jobs[a,b]=sorted(choices,key=lambda rz:len(templates(D[rz[0]])))
stats=Counter();progress=Counter();closed=[];nodes=0
for budget in (100000,1000000,10000000):
    for (a,b),choices in sorted(jobs.items(),key=lambda x:len(templates(D[x[1][0][0]]))):
        if monotonic()-start>244: break
        if (a,b) in closed:continue
        for r,z in choices:
            ts=templates(D[r])
            for i in range(progress[r,z],len(ts)):
                if monotonic()-start>244:break
                res,nn=test(ts[i],D[z],budget);stats[res]+=1;nodes+=nn
                if res:break
                progress[r,z]=i+1
            else:
                closed.append((a,b));print("All schedules UNSAT:",a,b,"red chart",r,"templates",len(ts),
                                            "elapsed",round(monotonic()-start,1),flush=True);break
    if monotonic()-start>244 or len(closed)==len(jobs):break
print("Remaining",[p for p in pairs if p not in closed])
print("Branches",dict(stats),"nodes",nodes,"seconds",round(monotonic()-start,1))
tmp.cleanup()
```
