```python
import hashlib
import itertools as it
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

import numpy as np

start = time.monotonic()
w = Path(tempfile.mkdtemp(prefix="s16-full-links-"))
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <unordered_map>
#include <vector>
using namespace std;
using K=uint64_t;
using Clock=chrono::steady_clock;
using VI=vector<int>;
K mix64(K x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct Table{
 vector<K> key;VI val;size_t mask,n=0;
 Table(size_t want=0){size_t m=256;while(m*7/10<want)m*=2;key.resize(m);val.resize(m);mask=m-1;}
 inline size_t slot(K x,K h)const{size_t i=h&mask;while(val[i]&&key[i]!=x)i=(i+1)&mask;return i;}
 inline int get(K x,K h)const{return val[slot(x,h)];}
 void put(K x,int z){
  if((n+1)*10>7*(mask+1)){Table t(n*2);for(size_t i=0;i<val.size();i++)if(val[i])t.put(key[i],val[i]);*this=move(t);}
  auto i=slot(x,mix64(x));assert(!val[i]);key[i]=x;val[i]=z;n++;
 }
 void del(K x,int z){
  size_t i=slot(x,mix64(x));assert(val[i]==z);
  for(size_t j=(i+1)&mask;val[j];j=(j+1)&mask){
   size_t h=mix64(key[j])&mask;
   if(((j-h)&mask)>=((j-i)&mask)){key[i]=key[j];val[i]=val[j];i=j;}
  }
  val[i]=0;n--;
 }
};
int A[120],B[120];
K tc(K x,int t){K d=((x>>A[t])^(x>>B[t]))&15;return x^(d<<A[t])^(d<<B[t]);}
int hd(K x,K y){K d=x^y;return __builtin_popcountll((d|(d>>1)|(d>>2)|(d>>3))&0x1111111111111111ULL);}
vector<K> readkeys(const char*p){
 ifstream f(p,ios::binary|ios::ate);assert(f);size_t n=f.tellg();assert(n%8==0);
 vector<K> a(n/8);f.seekg(0);assert(f.read((char*)a.data(),n));return a;
}
struct Var{K c,stamp=0;int wt=0,last=-1000000;bool on=false;};
struct Group{K base;int kind;VI rid,mask;};
vector<Group> groups;
VI missing,pos,weights,undoLog,focus;
vector<K> R;
vector<Var> vars(1);unordered_map<K,int> ids;
Table req,occ;
K epoch=0;int stepN=0;size_t best;mt19937 gen;
int id(K c){auto p=ids.emplace(c,int(vars.size()));if(p.second)vars.push_back(Var{c});return p.first->second;}
void setv(int z,bool on){
 auto &v=vars.at(z);assert(v.on!=on);v.on=on;v.wt=0;if(!on)v.last=stepN;
 for(int t=0;t<120;t++){
  K x=tc(v.c,t);int i=req.get(x,mix64(x))-1;
  if(on)occ.put(x,z);else occ.del(x,z);if(i<0)continue;
  if(on){assert(pos[i]>=0);int j=missing.back();missing[pos[i]]=j;pos[j]=pos[i];missing.pop_back();pos[i]=-1;v.wt+=weights[i];}
  else{assert(pos[i]==-1);pos[i]=missing.size();missing.push_back(i);}
 }
}
bool available(K c){
 for(int t=0;t<120;t++){K x=tc(c,t);if(occ.get(x,mix64(x)))return false;}return true;
}
void checkpoint(){if(missing.size()<=best){best=missing.size();undoLog.clear();}}
void rollback(){for(auto j=undoLog.rbegin();j!=undoLog.rend();++j)setv(abs(*j),*j<0);undoLog.clear();assert(missing.size()==best);}
struct Choice{K c=0;array<int,120> bl{};int n=0,score=-1000000000;};
void exchangeStep(int trials,bool noisy){
 int i;
 while(!focus.empty()&&pos[focus.back()]<0)focus.pop_back();
 if(!focus.empty()&&gen()%2==0){i=focus.back();focus.pop_back();}
 else i=gen()%5==0?missing.back():missing[gen()%missing.size()];
 K r=R[i];Choice bestMove;int clean=0,positive=0;
 static const int stride[]={1,7,11,13,17,19,23,29,31,37,41,43,47,49,53,59,61,67,71,73,77,79,83,89,91,97,101,103,107,109,113,119};
 int t=gen()%120,s=stride[gen()%32];
 for(int j=0;j<120;j++,t=(t+s)%120){
  if(j>=trials&&bestMove.c)break;
  K c=tc(r,t);if(hd(c,vars[1].c)<5||hd(c,vars[2].c)<5)continue;
  epoch++;Choice a;a.c=c;int gain=0;
  array<K,120>x,h;
  for(int u=0;u<120;u++){x[u]=tc(c,u);h[u]=mix64(x[u]);__builtin_prefetch(&occ.val[h[u]&occ.mask],0,1);__builtin_prefetch(&req.val[h[u]&req.mask],0,1);}
  for(int u=0;u<120;u++){
   int row=req.get(x[u],h[u]),z=occ.get(x[u],h[u]);
   if(row)gain+=weights[row-1];
   if(z&&vars[z].stamp!=epoch){assert(z>2);vars[z].stamp=epoch;a.bl[a.n++]=z;gain-=vars[z].wt;}
  }
  auto it=ids.find(c);bool tabu=it!=ids.end()&&stepN-vars[it->second].last<10;
  a.score=16*gain-3*a.n-100*tabu+int(gen()%(noisy?56:13));
  if(a.score>bestMove.score)bestMove=a;
  clean+=!a.n;positive+=gain>0&&!tabu;
  if(clean>=2||positive>=4)break;
 }
 assert(bestMove.c);
 for(int j=0;j<bestMove.n;j++){setv(bestMove.bl[j],false);undoLog.push_back(-bestMove.bl[j]);}
 int z=id(bestMove.c);setv(z,true);undoLog.push_back(z);checkpoint();
}
// Edmonds' augmenting-path algorithm, including odd blossom contractions.
struct Matcher{
 int n;vector<VI> g;VI mate,p,base,q;vector<char> used,bl;
 Matcher(int n):n(n),g(n),mate(n,-1),p(n),base(n),q(n),used(n),bl(n){}
 int lca(int a,int b){
  vector<char> mark(n);
  for(;;){a=base[a];mark[a]=1;if(mate[a]<0)break;a=p[mate[a]];}
  for(;;){b=base[b];if(mark[b])return b;b=p[mate[b]];}
 }
 void markpath(int v,int b,int child){
  while(base[v]!=b){bl[base[v]]=bl[base[mate[v]]]=1;p[v]=child;child=mate[v];v=p[mate[v]];}
 }
 bool augment(int root){
  fill(used.begin(),used.end(),0);fill(p.begin(),p.end(),-1);iota(base.begin(),base.end(),0);
  int lo=0,hi=0;q[hi++]=root;used[root]=1;
  while(lo<hi){
   int v=q[lo++];for(int u:g[v]){
    if(base[v]==base[u]||mate[v]==u)continue;
    if(u==root||(mate[u]!=-1&&p[mate[u]]!=-1)){
     int b=lca(v,u);fill(bl.begin(),bl.end(),0);markpath(v,b,u);markpath(u,b,v);
     for(int i=0;i<n;i++)if(bl[base[i]]){base[i]=b;if(!used[i]){used[i]=1;q[hi++]=i;}}
    }else if(p[u]<0){
     p[u]=v;
     if(mate[u]<0){while(u>=0){int pv=p[u],nu=pv>=0?mate[pv]:-1;mate[u]=pv;if(pv>=0)mate[pv]=u;u=nu;}return true;}
     u=mate[u];used[u]=1;q[hi++]=u;
    }
   }
  }return false;
 }
 int solve(){
  for(int v=0;v<n;v++)if(mate[v]<0)for(int u:g[v])if(mate[u]<0){mate[v]=u;mate[u]=v;break;}
  for(int v=0;v<n;v++)if(mate[v]<0)augment(v);
  return count(mate.begin(),mate.end(),-1);
 }
};
struct Stat{int empty=0,perfect=0,evenFail=0,odd=0,excess=0,maxDef=0,sample=-1;};
void diagnose(bool final){
 vector<int> order(groups.size());iota(order.begin(),order.end(),0);
 if(!final){shuffle(order.begin(),order.end(),gen);order.resize(180);}
 array<Stat,4> stats{};int inserted=0;
 for(int gi:order){
  const auto &g=groups[gi];auto &ss=stats[g.kind];VI at;
  for(int j=0;j<(int)g.rid.size();j++)if(pos[g.rid[j]]>=0)at.push_back(j);
  int n=at.size();if(!n){ss.empty++;ss.perfect++;continue;}Matcher m(n);
  for(int v=0;v<n;v++)for(int u=0;u<v;u++){
   int a=at[u],b=at[v];if(g.mask[a]&g.mask[b])continue;
   K c=g.base^R[g.rid[a]]^R[g.rid[b]];
   if(available(c)){m.g[u].push_back(v);m.g[v].push_back(u);}
  }
  int def=m.solve();
  if(!def)ss.perfect++;else if(n%2)ss.odd++;else ss.evenFail++;
  ss.excess+=def-(n%2);ss.maxDef=max(ss.maxDef,def);
  if(def>n%2&&ss.sample<0)ss.sample=gi;
  if(!final){
   // Try the proposed choices as actual shared centers, never independently
   // per link. Failed matches steer the next blocker exchanges.
   for(int v=0;v<n;v++){
    int u=m.mate[v];if(u<0){focus.push_back(g.rid[at[v]]);continue;}
    if(u<v)continue;
    K c=g.base^R[g.rid[at[u]]]^R[g.rid[at[v]]];
    if(available(c)){int z=id(c);setv(z,true);undoLog.push_back(z);inserted++;}
   }
  }
 }
 if(!final){checkpoint();return;}
 for(int j=0;j<4;j++){auto&s=stats[j];cout<<"kind="<<j<<" empty="<<s.empty<<" perfect_including_empty="<<s.perfect
  <<" even_failed="<<s.evenFail<<" odd="<<s.odd<<" deficiency_beyond_parity_sum="<<s.excess<<" max_def="<<s.maxDef<<" example_group="<<s.sample<<"\n";}
}
int main(int argc,char**argv){
 int u=0;for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){A[u]=4*i;B[u++]=4*j;}
 R=readkeys(argv[1]);auto warm=readkeys(argv[2]);auto data=readkeys(argv[3]);
 gen.seed(stoul(argv[5]));req=Table(R.size());occ=Table(8000000);
 for(int i=0;i<(int)R.size();i++)req.put(R[i],i+1);
 for(size_t i=0;i<data.size();){
  Group g;g.kind=data[i++];int n=data[i++];g.base=data[i++];
  for(int j=0;j<n;j++){K r=data[i++];int z=req.get(r,mix64(r));assert(z);g.rid.push_back(z-1);g.mask.push_back(data[i++]);}
  groups.push_back(move(g));
 }
 missing.resize(R.size());iota(missing.begin(),missing.end(),0);pos=missing;weights.assign(R.size(),1);
 for(K c:warm)setv(id(c),true);
 best=missing.size();auto begin=Clock::now();double sec=stod(argv[6]);int last=0;
 for(;!missing.empty();){
  if(!(stepN&127)&&chrono::duration<double>(Clock::now()-begin).count()>=sec)break;
  stepN++;size_t old=best;
  bool stalled=stepN-last>1000;
  exchangeStep(stepN<60000?36:stepN<130000?48:64,stalled&&gen()%5==0);
  if(best<old)last=stepN;
  if(stepN%10000==0&&best*2<R.size())diagnose(false);
  if(stepN%4000==0&&stalled){
   // Only uncovered rows are bumped: no cached selected-center weight changes.
   for(int i:missing)if(weights[i]<12&&gen()%3==0)weights[i]++;
  }
  if(stepN%50000==0)cout<<"step="<<stepN<<" best_missing="<<best<<endl;
 }
 rollback();vector<K>C;for(auto v:vars)if(v.on)C.push_back(v.c);
 sort(C.begin(),C.end());assert(occ.n==120*C.size());
 ofstream f(argv[4],ios::binary);assert(f.write((char*)C.data(),C.size()*8));f.close();
 cout<<"final steps="<<stepN<<" missing="<<best<<" centers="<<C.size()<<" products="<<occ.n<<endl;
 diagnose(true);
}
'''
(w/"s.cpp").write_text(cpp)
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                str(w/"s.cpp"),"-o",str(w/"s")],check=True)
U=np.uint64
T=list(it.combinations(range(16),2))
I,J=(4*np.array(T,dtype=U)).T
def pack(q):
    return sum(int(x)<<(4*i) for i,x in enumerate(q))
def change(q,cy):
    return sum((q[i]^q[j])<<(4*i) for i,j in zip(cy,cy[1:]+cy[:1]))
def pin(b):
    q=list(range(16))
    for cy in ([(0,1,2,3,4)] if not b else [(0,1,2,3),(4,5)]):
        for i,j in zip(cy,cy[1:]+cy[:1]):q[i]=j
    return q
def geometry(q,h):
    r=pack(q);em={e:change(q,e) for e in T}
    f=np.array([r^change(q,(s[0],)+tail) for s in it.combinations(range(16),4)
                for tail in it.permutations(s[1:])],dtype=U)
    gr=[];arr=[[],[]]
    def group(kind,base,used):
        E=[e for e in T if used.isdisjoint(e)]
        rows=[base^em[e] for e in E]
        rec=[2*h+kind,len(E),base]
        for x,(a,b) in zip(rows,E):rec.extend((x,(1<<a)|(1<<b)))
        gr.append(np.array(rec,dtype=U));arr[kind].append(rows)
    for a,b,c in it.combinations(range(16),3):
        for tri in ((a,b,c),(a,c,b)):
            group(0,r^change(q,tri),set(tri))
    for e,g in it.combinations(T,2):
        used=set(e+g)
        if len(used)==4:group(1,r^em[e]^em[g],used)
    return (f,*[np.array(x,dtype=U) for x in arr]),np.concatenate(gr)
def verify(C,R,roots,pins):
    assert set(pins)<=set(map(int,C)) and np.all(C[1:]>C[:-1])
    digs=((C[:,None]>>(4*np.arange(16,dtype=U)))&U(15)).astype(np.uint8)
    assert np.all(np.sort(digs,axis=1)==np.arange(16))
    par=np.zeros(len(C),dtype=bool)
    for i,j in T:par^=digs[:,i]>digs[:,j]
    assert not par.any()
    V=np.empty(120*len(C),dtype=U)
    for p in range(0,len(C),512):
        a=C[p:p+512,None];d=((a>>I)^(a>>J))&U(15)
        V[120*p:120*(p+len(a))]=(a^(d<<I)^(d<<J)).ravel()
    V.sort();assert np.all(V[1:]!=V[:-1])
    def hits(A):
        j=np.searchsorted(V,A)
        return (j<len(V))&(V[np.minimum(j,len(V)-1)]==A)
    counts=[]
    for f,l,g in roots:
        lh=hits(l);gh=hits(g)
        counts.append((int(hits(f).sum()),int(lh.sum()),int(lh.all(axis=1).sum()),
                       int(gh.sum())//3,int(gh.all(axis=1).sum())))
        assert int(gh.sum())%3==0
    print("verified shell hits",int(hits(R).sum()),"/",len(R),"centers",len(C),
          "distinct tc",len(V),"per root (four, 3+2, complete layers, triple, complete links)",counts,
          "sha256",hashlib.sha256(C.astype("<u8").tobytes()).hexdigest(),flush=True)
base=geometry(list(range(16)),0)
for b in (0,1):
    other=geometry(pin(b),1);roots=[base[0],other[0]]
    R=np.unique(np.concatenate([a.ravel() for rt in roots for a in rt]))
    pins=[pack(list(range(16))),pack(pin(b))]
    paths=[w/f"b{b}-{tag}.bin" for tag in ("rows","pins","groups","centers")]
    R.tofile(paths[0]);np.array(pins,dtype=U).tofile(paths[1])
    np.concatenate((base[1],other[1])).tofile(paths[2])
    budget=min(112,(281-(time.monotonic()-start))/(2-b)-11)
    print("branch",b,"all rows",len(R),"full search seconds",round(budget,1),
          "kind 0/1 = identity layer/link, 2/3 = q layer/link",flush=True)
    subprocess.run([str(w/"s"),*map(str,paths),str(160600+b),str(max(2,budget))],check=True)
    verify(np.fromfile(paths[3],dtype=U),R,roots,pins)
```
