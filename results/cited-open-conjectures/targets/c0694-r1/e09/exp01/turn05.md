```python
import ctypes as ct
import hashlib
import itertools as it
import random
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from pathlib import Path

import networkx as nx
import numpy as np
from pysat.solvers import Minicard

start = time.monotonic()
work = Path(tempfile.mkdtemp(prefix="s16-coupled-"))
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <numeric>
#include <random>
#include <unordered_map>
#include <vector>
namespace {
using namespace std;
using K=uint64_t;
K mix(K x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct Table{
 vector<K> key;vector<int> val;size_t mask,n=0;
 Table(size_t want=0){size_t m=256;while(m*7/10<want)m*=2;key.resize(m);val.resize(m);mask=m-1;}
 size_t slot(K x,K h)const{size_t i=h&mask;while(val[i]&&key[i]!=x)i=(i+1)&mask;return i;}
 int get(K x,K h)const{return val[slot(x,h)];}
 void put(K x,int z){
  if((n+1)*10>7*(mask+1)){Table t(n*2);for(size_t i=0;i<val.size();i++)if(val[i])t.put(key[i],val[i]);*this=move(t);}
  size_t i=slot(x,mix(x));assert(!val[i]);key[i]=x;val[i]=z;n++;
 }
 void del(K x,int z){
  size_t i=slot(x,mix(x));assert(val[i]==z);
  for(size_t j=(i+1)&mask;val[j];j=(j+1)&mask){
   size_t h=mix(key[j])&mask;
   if(((j-h)&mask)>=((j-i)&mask)){key[i]=key[j];val[i]=val[j];i=j;}
  }
  val[i]=0;n--;
 }
};
array<int,120>A,B;vector<K> rows;
K tc(K x,int t){K d=((x>>A[t])^(x>>B[t]))&15;return x^(d<<A[t])^(d<<B[t]);}
int hd(K x,K y){K d=x^y;return __builtin_popcountll((d|(d>>1)|(d>>2)|(d>>3))&0x1111111111111111ULL);}
struct Var{K c,stamp=0;int wt=0,last=-1000000;bool on=false,locked=false;};
vector<Var> vars;unordered_map<K,int> ids;Table req,occ;vector<int> missing,pos;
mt19937 gen;K epoch;int tick;
int id(K c){auto p=ids.emplace(c,int(vars.size()));if(p.second)vars.push_back(Var{c});return p.first->second;}
void setv(int z,bool on,vector<int>* lost=nullptr){
 auto &v=vars.at(z);assert(v.on!=on);v.on=on;v.wt=0;if(!on)v.last=tick;
 for(int t=0;t<120;t++){
  K x=tc(v.c,t),h=mix(x);int i=req.get(x,h)-1;
  if(on)occ.put(x,z);else occ.del(x,z);if(i<0)continue;
  if(on){assert(pos[i]>=0);int j=missing.back();missing[pos[i]]=j;pos[j]=pos[i];missing.pop_back();pos[i]=-1;v.wt++;}
  else{assert(pos[i]==-1);pos[i]=missing.size();missing.push_back(i);if(lost)lost->push_back(i);}
 }
}
struct Move{K c=0;array<int,120> bl{};int n=0,loss=0,hits=0,oldhits=0,score=-10000000;bool locked=false;};
void owners(K c,Move &m,bool weights){
 array<K,120> v,h;epoch++;
 for(int t=0;t<120;t++){v[t]=tc(c,t);h[t]=mix(v[t]);__builtin_prefetch(&occ.val[h[t]&occ.mask],0,1);
  if(weights)__builtin_prefetch(&req.val[h[t]&req.mask],0,1);}
 for(int t=0;t<120;t++){
  int z=occ.get(v[t],h[t]);if(weights&&req.get(v[t],h[t])){m.hits++;m.oldhits+=bool(z);}
  if(!z||vars[z].stamp==epoch)continue;
  vars[z].stamp=epoch;m.bl[m.n++]=z;m.loss+=vars[z].wt;m.locked|=vars[z].locked;
 }
}
bool allowed(K c){return hd(c,vars[1].c)>=5&&hd(c,vars[2].c)>=5;}
int nodes,successdepth;
bool augment(vector<int> pending,int depth,int budget,int width){
 pending.erase(remove_if(pending.begin(),pending.end(),[](int i){return pos[i]<0;}),pending.end());
 if(pending.empty()){successdepth=depth;return true;}
 if(!budget||nodes<=0||pending.size()>12)return false;
 nodes--;int i=pending[gen()%pending.size()];
 vector<Move> moves;
 for(int t=0;t<120;t++){
  K c=tc(rows[i],t);if(!allowed(c))continue;
  Move a;a.c=c;owners(c,a,true);
  if(a.locked)continue;
  int leaves=a.loss-a.oldhits;
  if(budget==1&&leaves)continue;
  a.score=-28*leaves-5*a.n+2*(a.hits-a.oldhits)+int(gen()%15);
  moves.push_back(a);
 }
 stable_sort(moves.begin(),moves.end(),[](auto &a,auto &b){return a.score>b.score;});
 for(int j=0;j<min(width,int(moves.size()));j++){
  auto &a=moves[j];vector<int> next=pending;
  for(int h=0;h<a.n;h++)setv(a.bl[h],false,&next);
  int z=id(a.c);setv(z,true);vars[z].locked=true;
  bool ok=augment(move(next),depth+1,budget-1,width);
  vars[z].locked=false;if(ok)return true;
  setv(z,false);for(int h=0;h<a.n;h++)setv(a.bl[h],true);
  if(nodes<=0)break;
 }
 return false;
}
}
extern "C" void s16_init(const uint64_t*r,int nr,const uint64_t*w,int nw,unsigned seed){
 int u=0;for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){A[u]=4*i;B[u++]=4*j;}
 gen.seed(seed);epoch=0;tick=0;req=Table(nr);occ=Table(std::max(size_t(nr)*44,size_t(nw)*120));
 rows.assign(r,r+nr);missing.resize(nr);std::iota(missing.begin(),missing.end(),0);pos=missing;
 for(int i=0;i<nr;i++)req.put(r[i],i+1);
 vars.clear();ids.clear();vars.push_back(Var{0});
 for(int i=0;i<nw;i++)setv(id(w[i]),true);
 vars[1].locked=vars[2].locked=true;
}
extern "C" int s16_walk(int steps,double sec){
 using namespace std;auto start=chrono::steady_clock::now();size_t best=missing.size();
 vector<int> undo;array<int,120> order;iota(order.begin(),order.end(),0);int st=0,last=0;
 for(;st<steps&&!missing.empty();st++){
  if(!(st&31)&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>=sec)break;
  tick++;K r=rows[(gen()%4==0)?missing.back():missing[gen()%missing.size()]];
  Move pick;int clean=0,positive=0;bool noisy=st-last>60&&gen()%5==0;
  for(int j=0;j<120;j++){
   swap(order[j],order[j+gen()%(120-j)]);K c=tc(r,order[j]);if(!allowed(c))continue;
   Move a;a.c=c;owners(c,a,true);assert(!a.locked);auto pi=ids.find(c);
   bool tabu=pi!=ids.end()&&tick-vars[pi->second].last<9;
   int gain=a.hits-a.loss;
   a.score=16*gain-2*a.n-55*tabu+int(gen()%(noisy?57:10));if(a.score>pick.score)pick=a;
   clean+=!a.n;positive+=gain>0&&!tabu;if(clean>=3||positive>=5)break;
  }
  assert(pick.c);
  for(int j=0;j<pick.n;j++){setv(pick.bl[j],false);undo.push_back(-pick.bl[j]);}
  int z=id(pick.c);setv(z,true);undo.push_back(z);
  if(missing.size()<=best){if(missing.size()<best)last=st;best=missing.size();undo.clear();}
 }
 for(auto j=undo.rbegin();j!=undo.rend();++j)setv(abs(*j),*j<0);
 assert(missing.size()==best);return st;
}
extern "C" int s16_aug(int i,int depth,int limit,int width){
 assert(pos.at(i)>=0);nodes=limit;successdepth=0;auto before=missing.size();
 bool ok=augment({i},0,depth,width);
 assert(ok?missing.size()<before:missing.size()==before);return ok?successdepth:0;
}
extern "C" int s16_holes(int*out){std::copy(missing.begin(),missing.end(),out);return missing.size();}
extern "C" int s16_centers(uint64_t*out){int n=0;for(auto v:vars)if(v.on)out[n++]=v.c;return n;}
extern "C" int s16_held(int z,int*out){int n=0;assert(vars.at(z).on);for(int t=0;t<120;t++){
 K x=tc(vars[z].c,t);int i=req.get(x,mix(x));if(i)out[n++]=i-1;}return n;}
extern "C" void s16_options(int i,uint64_t*c,int*ns,int*bl){
 for(int t=0;t<120;t++){c[t]=tc(rows.at(i),t);if(!allowed(c[t])){ns[t]=-1;continue;}
  Move m;owners(c[t],m,false);ns[t]=m.n;std::copy_n(m.bl.begin(),m.n,bl+120*t);}
}
extern "C" void s16_apply(const int*z,int n,const uint64_t*c,int m){
 for(int i=0;i<n;i++){assert(z[i]>2);setv(z[i],false);}
 for(int i=0;i<m;i++)setv(id(c[i]),true);
}
'''
(work/"e.cpp").write_text(src)
subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-shared","-fPIC",
                str(work/"e.cpp"),"-o",str(work/"e.so")],check=True)
lib=ct.CDLL(str(work/"e.so"))
U=np.uint64
p64=np.ctypeslib.ndpointer(dtype=U,flags="C_CONTIGUOUS")
p32=np.ctypeslib.ndpointer(dtype=np.int32,flags="C_CONTIGUOUS")
ii=ct.c_int
for name,args,ret in [
    ("init",[p64,ii,p64,ii,ct.c_uint],None),("walk",[ii,ct.c_double],ii),
    ("aug",[ii,ii,ii,ii],ii),("holes",[p32],ii),("centers",[p64],ii),
    ("held",[ii,p32],ii),("options",[ii,p64,p32,p32],None),
    ("apply",[p32,ii,p64,ii],None)]:
    f=getattr(lib,"s16_"+name);f.argtypes=args;f.restype=ret

T=list(it.combinations(range(16),2))
I,J=(4*np.array(T,dtype=U)).T
def prod(C):
    a=np.asarray(C,dtype=U).reshape(-1,1)
    d=((a>>I)^(a>>J))&U(15)
    return a^(d<<I)^(d<<J)
def pack(q):
    return sum(int(x)<<(4*i) for i,x in enumerate(q))
def change(q,cy):
    return sum((q[i]^q[j])<<(4*i) for i,j in zip(cy,cy[1:]+cy[:1]))
def pin(b):
    q=list(range(16))
    for cy in ([(0,1,2,3,4)] if not b else [(0,1,2,3),(4,5)]):
        for i,j in zip(cy,cy[1:]+cy[:1]):q[i]=j
    return q
identity=list(range(16))
D={(0,1),(2,3),(4,5),(6,7)}
def shell(q,k):
    r=pack(q);em={e:change(q,e) for e in T}
    f=np.array([r^change(q,(s[0],)+tail) for s in it.combinations(range(16),4)
                for tail in it.permutations(s[1:])],dtype=U)
    l=[];p=[];geom=[]
    for a,b,c in it.combinations(range(k),3):
        far=np.array([v for e,v in em.items() if not set(e).intersection((a,b,c))],dtype=U)
        for cy in ((a,b,c),(a,c,b)):l.append(U(r^change(q,cy))^far)
    for e,g in it.combinations(T,2):
        used=set(e+g)
        if len(used)!=4 or (max(used)>=k and not (e in D and g in D)):continue
        far=[h for h in T if not used.intersection(h)]
        base=r^em[e]^em[g];v=np.array([base^em[h] for h in far],dtype=U)
        p.append(v);geom.append((base,far,v))
    return f,np.array(l),np.array(p),geom

class Env:
    def __init__(self):
        self.cache={};self.owned={}
        self.keys=np.empty(120,dtype=U);self.ns=np.empty(120,np.int32)
        self.bl=np.empty((120,120),np.int32);self.buf=np.empty(120,np.int32)
    def choices(self,i):
        if i not in self.cache:
            lib.s16_options(i,self.keys,self.ns,self.bl)
            self.cache[i]={int(self.keys[t]):frozenset(map(int,self.bl[t,:n]))
                           for t,n in enumerate(self.ns.tolist()) if n>=0}
        return self.cache[i]
    def held(self,z):
        if z not in self.owned:
            n=lib.s16_held(z,self.buf);self.owned[z]=tuple(map(int,self.buf[:n]))
        return self.owned[z]

def link_tests(sh,R,H,env):
    holes=set(map(int,R[H]));cuts=[];fail=0
    for _,_,_,geom in sh:
        for base,E,v in geom:
            rr=[int(z) for z in v if int(z) in holes]
            if not rr:continue
            vm={int(z):e for z,e in zip(v,E)}
            G=nx.Graph();G.add_nodes_from(rr)
            for x,y in it.combinations(rr,2):
                if set(vm[x]).isdisjoint(vm[y]):
                    c=base^x^y
                    if env.choices(int(np.searchsorted(R,U(x)))).get(c)==frozenset():
                        G.add_edge(x,y)
            if 2*len(nx.max_weight_matching(G,maxcardinality=True))==len(rr):continue
            fail+=1
            for comp in nx.connected_components(G):
                if len(comp)%2:
                    inds=tuple(int(np.searchsorted(R,U(x))) for x in sorted(comp))
                    internal={base^x^y for x,y in it.combinations(comp,2)
                              if set(vm[x]).isdisjoint(vm[y])}
                    cuts.append((inds,internal))
    return fail,cuts

def repair(target,env,rng,deadline,cuts,stats):
    active=set();S=set(target)
    for depth in range(18):
        if time.monotonic()>=deadline or len(S)>1700:return False
        rr=sorted(S);ids={};kk=[];vv=[]
        for i in rr:
            v=[]
            for c,B in env.choices(i).items():
                if B<=active:
                    z=ids.get(c)
                    if z is None:z=ids[c]=len(kk)+1;kk.append(c)
                    v.append(z)
            vv.append(v)
        empty=[i for i,v in zip(rr,vv) if not v]
        if empty:core=empty
        else:
            top=len(kk);ass=list(range(top+1,top+1+len(rr)))
            def amo(s,v):
                if len(v)==2:s.add_clause([-v[0],-v[1]])
                elif len(v)>2:s.add_atmost(v,1)
            with Minicard() as s:
                for a,v in zip(ass,vv):s.add_clause([-a]+v);amo(s,v)
                loc={i:j for j,i in enumerate(rr)}
                for odd,inside in cuts:
                    if len(odd)>1 and all(i in loc for i in odd):
                        ext={z for i in odd for z in vv[loc[i]] if kk[z-1] not in inside}
                        s.add_clause([-ass[loc[i]] for i in odd]+sorted(ext))
                        stats["odd_cuts"]+=1
                core=None
                for _ in range(80):
                    if time.monotonic()>=deadline:return False
                    s.conf_budget(3000);ans=s.solve_limited(assumptions=ass)
                    stats["sat_calls"]+=1
                    if ans is None:return False
                    if not ans:
                        core=[rr[a-top-1] for a in s.get_core()]
                        stats["restricted_cores"]+=1
                        break
                    sel=np.array([kk[z-1] for z in s.get_model() if 0<z<=top],dtype=U)
                    x=np.sort(prod(sel).ravel());bad=np.unique(x[:-1][x[1:]==x[:-1]])
                    if not len(bad):
                        zz=np.array(sorted(active),dtype=np.int32)
                        lib.s16_apply(zz,len(zz),sel,len(sel))
                        stats["sat_repairs"]+=1
                        stats["max_release"]=max(stats["max_release"],len(active))
                        return True
                    for a in prod(bad):amo(s,[ids[int(c)] for c in a if int(c) in ids])
                    stats["product_amos"]+=len(bad)
                if core is None:return False
        cnt={i:len(v) for i,v in zip(rr,vv)}
        rng.shuffle(core);core.sort(key=cnt.get);old=len(active)
        for i in core[:10]:
            moves=[]
            for c,B in env.choices(i).items():
                outside=B-active
                if outside:
                    w=sum(1+len(env.held(z)) for z in outside)
                    moves.append((w+0.7*len(outside)+2.5*rng.random(),c,outside))
            moves.sort(key=lambda t:(t[0],t[1]))
            for _,_,out in moves[:(8 if len(core)<=2 else 3)]:
                for z in sorted(out):
                    assert z>2
                    if z not in active:active.add(z);S.update(env.held(z))
        stats["unlock_rounds"]+=1
        if len(active)==old:return False
    return False

def verify(C,R,sh,k,b):
    C=np.sort(C)
    assert len(np.unique(C))==len(C) and {pack(identity),pack(pin(b))}<=set(map(int,C))
    digits=((C[:,None]>>(4*np.arange(16,dtype=U)))&U(15)).astype(np.int16)
    assert np.all(np.sort(digits,axis=1)==np.arange(16))
    parity=np.zeros(len(C),dtype=np.uint8)
    for i,j in T:parity^=digits[:,i]>digits[:,j]
    assert not parity.any()
    V=np.empty(120*len(C),dtype=U)
    for i in range(0,len(C),512):V[120*i:120*(i+len(C[i:i+512]))]=prod(C[i:i+512]).ravel()
    V.sort();assert np.all(V[1:]!=V[:-1])
    def hits(A):
        j=np.searchsorted(V,A)
        return (j<len(V))&(V[np.minimum(j,len(V)-1)]==A)
    facts=[]
    for (f,l,p,_),q in zip(sh,(identity,pin(b))):
        rel=np.argsort(q)[digits];sq=np.take_along_axis(rel,rel,axis=1)
        isfour=(np.sum(rel!=np.arange(16),axis=1)==8)&np.all(sq==np.arange(16),axis=1)
        reuse=Counter()
        for v in rel[isfour]:
            es=[(i,int(j)) for i,j in enumerate(v) if i<j]
            reuse[sum(max(e+g)<k or (e in D and g in D) for e,g in it.combinations(es,2))]+=1
        facts.append((int(hits(f).sum()),int(hits(l).all(axis=1).sum()),len(l),
                      int(hits(p).all(axis=1).sum()),len(p),dict(sorted(reuse.items()))))
    n=int(hits(R).sum());np.save(work/f"branch{b}-k{k}.npy",C)
    print("EXACT",b,k,"required",n,"/",len(R),"centers",len(C),"distinct tc",len(V),
          "per-root (four hits, layers complete/of, links complete/of, 4-edge reuse)",
          facts,"sha256",hashlib.sha256(C.astype("<u8").tobytes()).hexdigest(),flush=True)
    return n

# A pin-covered row has NO alternative compatible with the mandatory pins.
# Conversely a four-cycle on disjoint labels is genuinely uncovered.
w=np.array([pack(identity),pack(pin(0))],dtype=U)
x=pack(identity)^change(identity,(12,13,14,15))
r=np.unique(np.append(prod(w).ravel(),U(x)))
lib.s16_init(r,len(r),w,len(w),1)
buf=np.empty(len(r),np.int32);out=np.empty(len(r),dtype=U)
h=lib.s16_holes(buf);assert h==1 and int(r[buf[0]])==x
i=int(buf[0]);assert Env().choices(i) and not Env().choices((i+1)%len(r))
assert lib.s16_aug(i,1,5,4)==1 and lib.s16_holes(buf)==0 and lib.s16_centers(out)==3
print("pin, product-owner and augmentation smoke checks passed",flush=True)

warm=[np.array([pack(identity),pack(pin(b))],dtype=U) for b in (0,1)]
for k,steps,walksec,total in [(6,40000,16,31),(8,44000,19,44),(10,48000,23,58)]:
    for b in (0,1):
        left=283-(time.monotonic()-start)
        if left<8:break
        cap=min(total,left-4)
        if k==10 and b==0:cap=min(cap,(left-5)/2)
        deadline=time.monotonic()+cap
        sh=[shell(q,k) for q in (identity,pin(b))]
        R=np.unique(np.concatenate([a.ravel() for f,l,p,_ in sh for a in (f,l,p)]))
        W=warm[b];seed=160500+13*k+b
        lib.s16_init(R,len(R),W,len(W),seed)
        st=lib.s16_walk(steps,min(walksec,max(1,cap*.65)))
        H=np.empty(len(R),np.int32);h=lib.s16_holes(H)
        env=Env();failed,cuts=link_tests(sh,R,H[:h],env)
        priorities={i for odd,_ in cuts for i in odd}
        print("repair start",b,k,"walk steps",st,"holes",h,"failed frozen matchings",failed,
              "odd components",dict(Counter(len(x) for x,_ in cuts)),flush=True)
        rng=random.Random(seed);stats=Counter();fail=0
        while h and time.monotonic()<deadline:
            pool=sorted(map(int,H[:h]));pr=sorted(priorities.intersection(pool))
            i=rng.choice(pr if pr and rng.random()<.5 else pool)
            if fail%4!=3:
                depth=4+min(5,fail//4)
                d=lib.s16_aug(i,depth,100+min(600,25*fail),4+min(4,fail//4))
                ok=bool(d)
                if ok:stats["augment_depth_"+str(d)]+=1
            else:
                ok=repair([i],env,rng,min(deadline,time.monotonic()+1.8),cuts,stats)
            h2=lib.s16_holes(H)
            if ok:
                assert h2<h
                fail=0;env=Env()
            else:
                assert h2==h
                fail+=1
                if fail%16==0 and deadline-time.monotonic()>1.5:
                    lib.s16_walk(800,.5);h2=lib.s16_holes(H);assert h2<=h
                    env=Env()
            h=h2
        C=np.empty(len(W)+len(R)+2,dtype=U);C=C[:lib.s16_centers(C)].copy()
        print("repairs",b,k,dict(stats),"remaining",h,flush=True)
        assert verify(C,R,sh,k,b)==len(R)-h
        pp=[pack(identity),pack(pin(b))]
        warm[b]=np.array(pp+sorted(set(map(int,C))-set(pp)),dtype=U)
```
