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

import numpy as np
from pysat.solvers import Minicard

start = time.monotonic()
work = Path(tempfile.mkdtemp(prefix="s16-core-repair-"))
cpp = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <numeric>
#include <random>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using K=uint64_t;
K mix64(K x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct Table{
    vector<K> key;vector<int> val;size_t mask,n=0;
    Table(size_t want=0){size_t m=256;while(m*7/10<want)m*=2;key.resize(m);val.resize(m);mask=m-1;}
    size_t slot(K x,K h)const{size_t i=h&mask;while(val[i]&&key[i]!=x)i=(i+1)&mask;return i;}
    int get(K x,K h)const{return val[slot(x,h)];}
    void add(K x,int v){
        if((n+1)*10>7*(mask+1)){
            Table t(n*2);for(size_t i=0;i<val.size();i++)if(val[i])t.add(key[i],val[i]);*this=move(t);
        }
        size_t i=slot(x,mix64(x));if(val[i])throw logic_error("double hit");key[i]=x;val[i]=v;n++;
    }
    void del(K x,int v){
        size_t i=slot(x,mix64(x));if(val[i]!=v)throw logic_error("wrong owner");
        for(size_t j=(i+1)&mask;val[j];j=(j+1)&mask){
            size_t h=mix64(key[j])&mask;
            if(((j-h)&mask)>=((j-i)&mask)){key[i]=key[j];val[i]=val[j];i=j;}
        }
        val[i]=0;n--;
    }
};
array<int,120>A,B;
K tc(K x,int t){K d=((x>>A[t])^(x>>B[t]))&15;return x^(d<<A[t])^(d<<B[t]);}
int hd(K x,K y){K d=x^y;return __builtin_popcountll((d|(d>>1)|(d>>2)|(d>>3))&0x1111111111111111ULL);}
struct Var{K c,stamp=0;int wt=0,last=-1000000;bool on=false;};
vector<Var> var;unordered_map<K,int> ids;
vector<K> R;vector<int> miss,pos;
Table req,occ;mt19937 gen;K epoch;int step;
int id(K c){auto p=ids.emplace(c,int(var.size()));if(p.second)var.push_back(Var{c});return p.first->second;}
void setv(int z,bool on){
    auto &v=var[z];if(v.on==on)throw logic_error("state");v.on=on;v.wt=0;if(!on)v.last=step;
    for(int t=0;t<120;t++){
        K x=tc(v.c,t);int i=req.get(x,mix64(x))-1;
        if(on)occ.add(x,z);else occ.del(x,z);if(i<0)continue;
        if(on){int j=miss.back();miss[pos[i]]=j;pos[j]=pos[i];miss.pop_back();pos[i]=-1;v.wt++;}
        else{pos[i]=miss.size();miss.push_back(i);}
    }
}
extern "C" void init(const K*r,int nr,const K*w,int nw,int seed){
    int u=0;for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){A[u]=4*i;B[u++]=4*j;}
    gen.seed(seed);epoch=0;step=0;req=Table(nr);occ=Table(max(size_t(nr)*44,size_t(nw)*120));
    R.assign(r,r+nr);miss.resize(nr);iota(miss.begin(),miss.end(),0);pos=miss;
    for(int i=0;i<nr;i++)req.add(r[i],i+1);
    var.clear();ids.clear();var.push_back(Var{0});
    for(int i=0;i<nw;i++)setv(id(w[i]),true);
}
struct Move{K c=0;array<int,120> bl;int n=0,loss=0,hits=0,score=-10000000;};
void owners(K c,Move &m,bool weights){
    array<K,120> v,h;epoch++;
    for(int t=0;t<120;t++){
        v[t]=tc(c,t);h[t]=mix64(v[t]);__builtin_prefetch(&occ.val[h[t]&occ.mask],0,1);
        if(weights)__builtin_prefetch(&req.val[h[t]&req.mask],0,1);
    }
    for(int t=0;t<120;t++){
        if(weights)m.hits+=bool(req.get(v[t],h[t]));
        int z=occ.get(v[t],h[t]);if(!z||var[z].stamp==epoch)continue;
        var[z].stamp=epoch;m.bl[m.n++]=z;m.loss+=var[z].wt;
    }
}
extern "C" int walk(double seconds,int maxsteps){
    auto begin=chrono::steady_clock::now();size_t best=miss.size();int st=0,last=0;
    vector<int> undo;array<int,120> order;iota(order.begin(),order.end(),0);
    for(;st<maxsteps&&!miss.empty();st++){
        if(!(st&31)&&chrono::duration<double>(chrono::steady_clock::now()-begin).count()>=seconds)break;
        step++;K r=R[(gen()%4==0)?miss.back():miss[gen()%miss.size()]];
        Move pick;int clean=0,positive=0;bool noisy=st-last>60&&gen()%5==0;
        for(int j=0;j<120;j++){
            swap(order[j],order[j+gen()%(120-j)]);K c=tc(r,order[j]);
            if(hd(c,var[1].c)<5||hd(c,var[2].c)<5)continue;
            Move a;a.c=c;owners(c,a,true);auto pi=ids.find(c);
            bool tabu=pi!=ids.end()&&step-var[pi->second].last<9;
            int gain=a.hits-a.loss;
            a.score=16*gain-2*a.n-55*tabu+int(gen()%(noisy?57:10));
            if(a.score>pick.score)pick=a;
            clean+=!a.n;positive+=gain>0&&!tabu;if(clean>=3||positive>=5)break;
        }
        if(!pick.c)throw logic_error("no pin-compatible choice");
        for(int j=0;j<pick.n;j++){setv(pick.bl[j],false);undo.push_back(-pick.bl[j]);}
        int z=id(pick.c);setv(z,true);undo.push_back(z);
        if(miss.size()<=best){if(miss.size()<best)last=st;best=miss.size();undo.clear();}
    }
    for(auto j=undo.rbegin();j!=undo.rend();++j)setv(abs(*j),*j<0);
    return st;
}
extern "C" int holes(int*out){copy(miss.begin(),miss.end(),out);return miss.size();}
extern "C" int centers(K*out){int n=0;for(auto v:var)if(v.on)out[n++]=v.c;return n;}
extern "C" int covered(int z,int*out){int n=0;for(int t=0;t<120;t++){K x=tc(var[z].c,t);int i=req.get(x,mix64(x));if(i)out[n++]=i-1;}return n;}
extern "C" void choices(int i,K*keys,int*ns,int*bl){
    for(int t=0;t<120;t++){
        K c=keys[t]=tc(R[i],t);if(hd(c,var[1].c)<5||hd(c,var[2].c)<5){ns[t]=-1;continue;}
        Move m;owners(c,m,false);ns[t]=m.n;copy(m.bl.begin(),m.bl.begin()+m.n,bl+120*t);
    }
}
extern "C" void replace_vars(const int*z,int n,const K*c,int m){
    for(int i=0;i<n;i++){if(z[i]<=2)throw logic_error("pin release");setv(z[i],false);}
    for(int i=0;i<m;i++)setv(id(c[i]),true);
}
'''
(work/"engine.cpp").write_text(cpp)
subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-shared","-fPIC",
                str(work/"engine.cpp"),"-o",str(work/"engine.so")],check=True)
lib=ct.CDLL(str(work/"engine.so"))
U=np.uint64
p64=np.ctypeslib.ndpointer(dtype=U,flags="C_CONTIGUOUS")
p32=np.ctypeslib.ndpointer(dtype=np.int32,flags="C_CONTIGUOUS")
for name,args,ret in [
    ("init",[p64,ct.c_int,p64,ct.c_int,ct.c_int],None),
    ("walk",[ct.c_double,ct.c_int],ct.c_int),
    ("holes",[p32],ct.c_int),("centers",[p64],ct.c_int),
    ("covered",[ct.c_int,p32],ct.c_int),("choices",[ct.c_int,p64,p32,p32],None),
    ("replace_vars",[p32,ct.c_int,p64,ct.c_int],None)]:
    f=getattr(lib,name);f.argtypes=args;f.restype=ret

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
    l=[];p=[]
    for a,b,c in it.combinations(range(k),3):
        far=np.array([v for e,v in em.items() if not set(e).intersection((a,b,c))],dtype=U)
        for cy in ((a,b,c),(a,c,b)):l.append(U(r^change(q,cy))^far)
    for e,g in it.combinations(T,2):
        used=set(e+g)
        if len(used)!=4 or (max(used)>=k and not (e in D and g in D)):continue
        far=np.array([v for h,v in em.items() if not used.intersection(h)],dtype=U)
        p.append(U(r^em[e]^em[g])^far)
    return f,np.array(l),np.array(p)

def attempt(holes,rng,deadline,stats):
    # Every active Boolean is an actual packed permutation, independent of which
    # row, layer, link or root generated it. Only the two pins are permanently locked.
    info={};owns={}
    keys=np.empty(120,dtype=U);ns=np.empty(120,np.int32);bl=np.empty((120,120),np.int32)
    buf=np.empty(120,np.int32)
    def choices(i):
        if i not in info:
            lib.choices(i,keys,ns,bl)
            info[i]=[(int(keys[t]),frozenset(map(int,bl[t,:n])))
                     for t,n in enumerate(ns.tolist()) if n>=0]
        return info[i]
    def held(z):
        if z not in owns:
            n=lib.covered(z,buf);owns[z]=tuple(map(int,buf[:n]))
        return owns[z]
    active=set();S=set(holes)
    for depth in range(13):
        if len(S)>1600 or time.monotonic()>=deadline:return False
        rows=sorted(S);ids={};vv=[];kk=[]
        for i in rows:
            v=[]
            for c,B in choices(i):
                if B<=active:
                    z=ids.get(c)
                    if z is None:
                        z=ids[c]=len(kk)+1;kk.append(c)
                    v.append(z)
            vv.append(v)
        empty=[i for i,v in zip(rows,vv) if not v]
        if empty:
            core=empty
        else:
            top=len(kk);ass=[top+1+j for j in range(len(rows))]
            def amo(s,v):
                if len(v)==2:s.add_clause([-v[0],-v[1]])
                elif len(v)>2:s.add_atmost(v,1)
            with Minicard() as s:
                for a,v in zip(ass,vv):
                    s.add_clause([-a]+v);amo(s,v)
                core=None
                for _ in range(80):
                    if time.monotonic()>=deadline:return False
                    s.conf_budget(5000)
                    ans=s.solve_limited(assumptions=ass)
                    stats["sat_calls"]+=1
                    if ans is None:
                        stats["conflict_budget"]+=1
                        return False
                    if not ans:
                        core=[rows[a-top-1] for a in s.get_core()]
                        stats["failed_cores"]+=1
                        break
                    sel=np.array([kk[z-1] for z in s.get_model() if 0<z<=top],dtype=U)
                    x=prod(sel).ravel();x.sort()
                    bad=np.unique(x[:-1][x[1:]==x[:-1]])
                    if not len(bad):
                        zz=np.array(sorted(active),dtype=np.int32)
                        lib.replace_vars(zz,len(zz),sel,len(sel))
                        stats["repairs"]+=1
                        stats["released_on_success"]+=len(active)
                        stats["max_release"]=max(stats["max_release"],len(active))
                        return True
                    # A product AMO excludes every colliding pair in the current
                    # candidate pool, including off-shell and cross-root pairs.
                    for ns2 in prod(bad):
                        amo(s,[ids[int(c)] for c in ns2 if int(c) in ids])
                    stats["product_amos"]+=len(bad)
                if core is None:return False
        # The core cannot be repaired with the other centers frozen. Unlock
        # actual obstructing centers and require ALL rows they previously hit.
        order={r:len(v) for r,v in zip(rows,vv)}
        rng.shuffle(core);core.sort(key=order.get)
        old=len(active)
        for i in core[:10]:
            moves=[]
            for c,B in choices(i):
                outside=B-active
                if outside:
                    w=sum(1+len(held(z)) for z in outside)
                    moves.append((w+0.8*len(outside)+2.5*rng.random(),c,outside))
            moves.sort(key=lambda t:(t[0],t[1]))
            take=5 if len(core)<=2 else 2
            for _,_,outside in moves[:take]:
                for z in outside:
                    assert z>2
                    if z not in active:
                        active.add(z);S.update(held(z))
        stats["unlock_rounds"]+=1
        if len(active)==old:return False
    return False

def verify(C,R,sh,k,b):
    C=np.sort(C)
    assert len(np.unique(C))==len(C) and set([pack(identity),pack(pin(b))])<=set(map(int,C))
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
    for (f,l,p),q in zip(sh,(identity,pin(b))):
        rel=np.argsort(q)[digits];sq=np.take_along_axis(rel,rel,axis=1)
        isfour=(np.sum(rel!=np.arange(16),axis=1)==8)&np.all(sq==np.arange(16),axis=1)
        reuse=Counter()
        for v in rel[isfour]:
            es=[(i,int(j)) for i,j in enumerate(v) if i<j]
            reuse[sum(max(e+g)<k or (e in D and g in D)
                      for e,g in it.combinations(es,2))]+=1
        facts.append((int(hits(f).sum()),int(hits(l).all(axis=1).sum()),len(l),
                      int(hits(p).all(axis=1).sum()),len(p),dict(sorted(reuse.items()))))
    n=int(hits(R).sum())
    np.save(work/f"branch{b}-k{k}.npy",C)
    print("EXACT",b,k,"rows",n,"/",len(R),"centers",len(C),"distinct tc",len(V),
          "per-root (four hits, layers complete/of, links complete/of, four-edge-center link reuse histogram)",
          facts,"sha256",hashlib.sha256(C.astype("<u8").tobytes()).hexdigest(),flush=True)
    return n

print("workspace",work,flush=True)
warm=[np.array([pack(identity),pack(pin(b))],dtype=U) for b in (0,1)]
for k,walktime,repairtime in [(6,11,15),(8,15,26),(10,22,44)]:
    for b in (0,1):
        left=282-(time.monotonic()-start)
        if left<8:break
        cap=min(walktime+repairtime,left-4)
        if k==10 and b==0:cap=min(cap,(left-5)/2)
        deadline=time.monotonic()+cap
        sh=[shell(q,k) for q in (identity,pin(b))]
        R=np.unique(np.concatenate([a.ravel() for root in sh for a in root]))
        W=warm[b];seed=160300+k*13+b
        lib.init(R,len(R),W,len(W),seed)
        steps=lib.walk(min(walktime,max(1,cap*.65)),150000)
        H=np.empty(len(R),np.int32);h=lib.holes(H)
        print("repair start",b,k,"walk steps",steps,"holes",h,flush=True)
        rng=random.Random(seed)
        stats=Counter();fail=0
        while h and time.monotonic()<deadline:
            size=1 if fail or h<4 else min(4,h)
            targets=rng.sample(sorted(map(int,H[:h])),size)
            ok=attempt(targets,rng,min(deadline,time.monotonic()+min(6,1.2+0.12*fail)),stats)
            h2=lib.holes(H)
            if ok:
                assert h2<=h-size
                fail=0
            else:
                assert h2==h
                fail+=1
                if fail%10==0 and deadline-time.monotonic()>1.5:
                    lib.walk(.45,1500);h2=lib.holes(H);assert h2<=h
            h=h2
        C=np.empty(len(W)+len(R)+2,dtype=U)
        C=C[:lib.centers(C)].copy()
        print("core repair",b,k,dict(stats),"remaining",h,flush=True)
        assert verify(C,R,sh,k,b)==len(R)-h
        pp=[pack(identity),pack(pin(b))]
        warm[b]=np.array(pp+sorted(set(map(int,C))-set(pp)),dtype=U)
```
