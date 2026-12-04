```python
import itertools as it
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

import numpy as np

start = time.monotonic()
work = Path(tempfile.mkdtemp(prefix="s16-exchange-"))
old = Path("/tmp/s16-links-z1al86vr")
cpp = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <vector>
#include <unordered_map>
using namespace std;
using K=uint64_t;
using Clock=chrono::steady_clock;
static inline K mix(K x){
    x^=x>>30; x*=0xbf58476d1ce4e5b9ULL;
    x^=x>>27; x*=0x94d049bb133111ebULL; return x^(x>>31);
}
struct Table{
    vector<K> key; vector<int> val; size_t mask,n=0;
    Table(size_t want=0){
        size_t m=256; while(m*7/10<want)m*=2;
        key.resize(m);val.resize(m);mask=m-1;
    }
    inline size_t slot(K x,K h) const {
        size_t i=h&mask;
        while(val[i]&&key[i]!=x)i=(i+1)&mask;
        return i;
    }
    inline int get(K x,K h) const {return val[slot(x,h)];}
    void add(K x,int v){
        if((n+1)*10>7*(mask+1)){
            Table t(n*2);
            for(size_t i=0;i<val.size();i++)if(val[i])t.add(key[i],val[i]);
            *this=move(t);
        }
        size_t i=slot(x,mix(x)); if(val[i])throw logic_error("duplicate product");
        key[i]=x;val[i]=v;n++;
    }
    void del(K x,int owner){
        size_t i=slot(x,mix(x));
        if(val[i]!=owner)throw logic_error("wrong product owner");
        for(size_t j=(i+1)&mask;val[j];j=(j+1)&mask){
            size_t h=mix(key[j])&mask;
            if(((j-h)&mask)>=((j-i)&mask)){key[i]=key[j];val[i]=val[j];i=j;}
        }
        val[i]=0;n--;
    }
};
array<int,120> A,B;
inline K neighbor(K x,int t){
    K d=((x>>A[t])^(x>>B[t]))&15;return x^(d<<A[t])^(d<<B[t]);
}
inline int dist(K x,K y){
    K d=x^y;return __builtin_popcountll((d|(d>>1)|(d>>2)|(d>>3))&0x1111111111111111ULL);
}
vector<K> load(const char *p){
    ifstream f(p,ios::binary|ios::ate);if(!f)throw runtime_error("input open");
    size_t bytes=f.tellg();vector<K> x(bytes/8);f.seekg(0);
    if(bytes%8||!f.read((char*)x.data(),bytes))throw runtime_error("input read");
    return x;
}
struct Var{K c,stamp=0;int wt=0,last=-1000000;bool on=false;};
struct Choice{
    K c=0; int num=0,hits=0,loss=0,score=-10000000;
    array<int,120> block;
};
int main(int argc,char**argv){
    int u=0;for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){A[u]=4*i;B[u++]=4*j;}
    auto R=load(argv[1]),warm=load(argv[2]); if(warm.size()<2)return 2;
    K p0=warm[0],p1=warm[1]; mt19937 gen(stoul(argv[4]));
    double limit=stod(argv[5]);auto start=Clock::now();
    Table req(R.size()),occ(min<size_t>(120*warm.size()+10000,5000000));
    vector<int> missing(R.size()),pos(R.size());
    iota(missing.begin(),missing.end(),0);pos=missing;
    for(int i=0;i<(int)R.size();i++)req.add(R[i],i+1);
    vector<Var> var(1); unordered_map<K,int> ids;
    auto id=[&](K c){
        auto [p,newvar]=ids.emplace(c,(int)var.size());
        if(newvar)var.push_back(Var{c});
        return p->second;
    };
    int step=0;
    auto setvar=[&](int z,bool on){
        auto &v=var[z];if(v.on==on)throw logic_error("Boolean state");
        v.on=on;v.wt=0;if(!on)v.last=step;
        for(int t=0;t<120;t++){
            K r=neighbor(v.c,t);int i=req.get(r,mix(r))-1;
            if(on)occ.add(r,z);else occ.del(r,z);
            if(i<0)continue;
            if(on){
                if(pos[i]<0)throw logic_error("row already hit");
                int j=missing.back();missing[pos[i]]=j;pos[j]=pos[i];
                missing.pop_back();pos[i]=-1;v.wt++;
            }else{
                if(pos[i]!=-1)throw logic_error("row already missing");
                pos[i]=missing.size();missing.push_back(i);
            }
        }
    };
    for(K c:warm)setvar(id(c),true);
    size_t initial=missing.size(),best=initial;
    vector<int> undo;K epoch=0,examined=0,exchanges=0,blockedSteps=0;
    array<int,120> order;iota(order.begin(),order.end(),0);
    int lastImprove=0;
    while(!missing.empty()){
        if((step&15)==0&&chrono::duration<double>(Clock::now()-start).count()>=limit)break;
        step++;
        int i=((gen()%4==0)?missing.back():missing[gen()%missing.size()]);
        K r=R[i];Choice pick;int clean=0,positive=0;
        bool noisy=step-lastImprove>80 && gen()%5==0;
        for(int j=0;j<120;j++){
            swap(order[j],order[j+gen()%(120-j)]);
            K c=neighbor(r,order[j]);if(dist(c,p0)<5||dist(c,p1)<5)continue;
            examined++;epoch++;Choice a;a.c=c;
            array<K,120> pr,hash;
            for(int t=0;t<120;t++){
                K x=pr[t]=neighbor(c,t),h=hash[t]=mix(x);
                __builtin_prefetch(&occ.val[h&occ.mask],0,1);
                __builtin_prefetch(&req.val[h&req.mask],0,1);
            }
            for(int t=0;t<120;t++){
                K x=pr[t],h=hash[t];int z=occ.get(x,h);
                a.hits+=bool(req.get(x,h));
                if(z && var[z].stamp!=epoch){
                    if(z<=2)throw logic_error("pin conflict passed distance check");
                    var[z].stamp=epoch;a.block[a.num++]=z;a.loss+=var[z].wt;
                }
            }
            int gain=a.hits-a.loss;
            auto prev=ids.find(c);
            bool tabu=prev!=ids.end()&&step-var[prev->second].last<9;
            a.score=16*gain-2*a.num-55*tabu+int(gen()%(noisy?57:10));
            if(a.score>pick.score)pick=a;
            clean+=a.num==0;positive+=gain>0&&!tabu;
            if(clean>=3||positive>=5)break;
        }
        if(pick.score==-10000000)throw logic_error("no pin-compatible neighbor");
        blockedSteps+=pick.num!=0;exchanges+=pick.num;
        for(int j=0;j<pick.num;j++){
            int z=pick.block[j];setvar(z,false);undo.push_back(-z);
        }
        int z=id(pick.c);setvar(z,true);undo.push_back(z);
        if(missing.size()<=best){
            if(missing.size()<best)lastImprove=step;
            best=missing.size();undo.clear();
        }
    }
    for(auto j=undo.rbegin();j!=undo.rend();++j)setvar(abs(*j),*j<0);
    if(missing.size()!=best)throw logic_error("rollback");
    vector<K> C;for(auto v:var)if(v.on)C.push_back(v.c);
    sort(C.begin(),C.end());if(occ.n!=120*C.size())throw logic_error("product count");
    ofstream f(argv[3],ios::binary);f.write((char*)C.data(),C.size()*8);
    if(!f)return 3;
    cout<<"initial_missing="<<initial<<" best_missing="<<best<<" steps="<<step
        <<" candidates_examined="<<examined<<" blocker_exchanges="<<blockedSteps
        <<" centers_retracted="<<exchanges<<" centers="<<C.size()<<endl;
}
'''
(work/"walk.cpp").write_text(cpp)
compiler = shutil.which("g++") or shutil.which("clang++")
subprocess.run([compiler,"-O3","-std=c++17",str(work/"walk.cpp"),"-o",str(work/"walk")],
               check=True)

U = np.uint64
T = list(it.combinations(range(16),2))
I,J = (4*np.array(T,dtype=U)).T
def pack(q):
    return sum(x << (4*i) for i,x in enumerate(q))
def change(q,cy):
    return sum((q[i]^q[j]) << (4*i) for i,j in zip(cy,cy[1:]+cy[:1]))
def pin(b):
    q = list(range(16))
    for cy in ([(0,1,2,3,4)] if not b else [(0,1,2,3),(4,5)]):
        for i,j in zip(cy,cy[1:]+cy[:1]):
            q[i]=j
    return q
D = {(0,1),(2,3),(4,5),(6,7)}
def shell(q):
    root=pack(q)
    em={e:change(q,e) for e in T}
    four=[root^change(q,(s[0],)+tail) for s in it.combinations(range(16),4)
          for tail in it.permutations(s[1:])]
    layers,links,lt,pt=[],[],[],[]
    for s in it.combinations(range(16),3):
        far=[em[e] for e in T if not set(e).intersection(s)]
        for cy in [s,(s[0],s[2],s[1])]:
            layers.append(U(root^change(q,cy))^np.array(far,dtype=U))
            lt.append(max(s)+1)
    for e,f in it.combinations(T,2):
        used=set(e+f)
        if len(used)!=4:continue
        far=np.array([em[g] for g in T if not used.intersection(g)],dtype=U)
        links.append(U(root^em[e]^em[f])^far)
        pt.append(0 if e in D and f in D else max(used)+1)
    return (np.array(four,dtype=U),np.array(layers),np.array(links),
            np.array(lt),np.array(pt))
shell0=shell(list(range(16)))
shells=[(shell0,shell(pin(b))) for b in (0,1)]
def req(sh,k):
    return np.unique(np.concatenate([a.ravel() for f,l,p,lt,pt in sh
                                     for a in (f,l[lt<=k],p[pt<=k])]))
def verify(C,R,sh,k,b):
    # Independent factorization and uniqueness check, including off-shell products.
    V=np.empty(120*len(C),dtype=U)
    for i in range(0,len(C),512):
        a=C[i:i+512,None]
        d=((a>>I)^(a>>J))&U(15)
        V[120*i:120*(i+len(a))]=(a^(d<<I)^(d<<J)).ravel()
    V.sort()
    assert np.all(V[1:]!=V[:-1])
    def hits(A):
        j=np.searchsorted(V,A)
        return (j<len(V)) & (V[np.minimum(j,len(V)-1)]==A)
    assert {pack(list(range(16))),pack(pin(b))}<=set(map(int,C))
    hist=[]
    for f,l,p,lt,pt in sh:
        lh=hits(l);ph=hits(p)
        hist.append((int(hits(f).sum()),
                     int(lh[lt<=k].all(axis=1).sum()),int((lt<=k).sum()),
                     int(ph[pt<=k].all(axis=1).sum()),int((pt<=k).sum()),
                     int(lh.all(axis=1).sum()),int(ph.all(axis=1).sum())))
    print("verified",b,k,"target hits",int(hits(R).sum()),"/",len(R),
          "distinct tc",len(V),
          "per root (four hits,complete target layers/of,complete target links/of,all complete layers,all complete links)",
          hist,flush=True)
warm=[]
for b in (0,1):
    p=[pack(list(range(16))),pack(pin(b))]
    fn=old/f"b{b}-k5-f8.npy"
    if fn.is_file():
        p+=sorted(set(map(int,np.load(fn)))-set(p))
    warm.append(p)
print("workspace",work,"initial sizes",list(map(len,warm)),flush=True)
for k,sec in [(6,20),(8,20),(10,22),(16,47)]:
    for b in (0,1):
        left=282-(time.monotonic()-start)
        if left<8:break
        budget=min(sec,left-5)
        R=req(shells[b],k)
        R.astype("<u8").tofile(work/"rows.bin")
        np.array(warm[b],dtype="<u8").tofile(work/"warm.bin")
        dest=work/f"b{b}-k{k}.u64"
        print("search",b,k,"joint rows",len(R),"seconds",round(budget,1),flush=True)
        subprocess.run([str(work/"walk"),str(work/"rows.bin"),str(work/"warm.bin"),
                        str(dest),str(160020+101*b+k),str(budget)],check=True)
        C=np.fromfile(dest,dtype="<u8")
        verify(C,R,shells[b],k,b)
        p=[pack(list(range(16))),pack(pin(b))]
        warm[b]=p+sorted(set(map(int,C))-set(p))
```
