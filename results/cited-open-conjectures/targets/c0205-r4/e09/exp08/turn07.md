```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
from threading import Timer
import random, shutil, subprocess
from pysat.card import CardEnc, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

seed=(164,305,168,338,329,196,148,38,11)
initial={
    2:[5128,17153,32898,5152,13312,34884,16772,289,34945,8216,10752,4248,1552,540,102,16451],
    3:[532496,6303748,2098185,1050628,163904,540864,172048,2099202,1054208,70918,6294016,
       4259968,1048961,344064,40976,524400,788512,802848,16394,401408,4194313,1048840,641]
}
def bits(m):
    while m:
        b=m&-m;yield b.bit_length()-1;m-=b

def setup(t):
    f=[g for g in range(9) for _ in range(1 if g in (0,6) else t)]
    u=f.index(1);v=f.index(5);n=len(f)
    X=sum(1<<i for i,g in enumerate(f) if g in (1,3,4,8))
    S=(1<<f.index(0))|(1<<f.index(6))
    E=[(i,j) for i in range(n) for j in range(n) if i!=j
       and (f[i]==f[j] or seed[f[i]]>>f[j]&1)
       and ((f[i],f[j])!=(1,5) or (i,j)==(u,v))]
    return f,u,v,X,S,E

def reach(A,i,s):
    x=z=1<<i
    while z:
        w=0
        for b in bits(z):w|=A[b]
        z=w&~(x|s);x|=z
    return x

def verify(t,A):
    f,u,v,X,S,E=setup(t);n=len(f);full=(1<<n)-1
    arcs={(i,j) for i,row in enumerate(A) for j in bits(row)}
    assert len(A)==n and arcs<=set(E)
    assert {(f[i],f[j]) for i,j in arcs if f[i]!=f[j]}=={
        (i,j) for i in range(9) for j in bits(seed[i])}
    B=[sum(1<<i for i,row in enumerate(A) if row>>j&1) for j in range(n)]
    assert all(min(x.bit_count(),y.bit_count())>=3 and max(x.bit_count(),y.bit_count())>=4
               for x,y in zip(A,B))
    assert A[u].bit_count()>=4 and B[v].bit_count()>=4
    W={};heavy={};bad=[]
    ds=[sum(1<<i for i in ss) for k in range(3) for ss in combinations(range(n),k)]
    for s in ds:
        rem=full^s;i=(rem&-rem).bit_length()-1
        assert reach(A,i,s)==rem==reach(B,i,s)
    for i,j in sorted(arcs):
        e=i,j
        if A[i].bit_count()==3:x=1<<i;s=A[i]^(1<<j)
        elif B[j].bit_count()==3:s=B[j]^(1<<i);x=full^(s|(1<<j))
        else:
            if e==(u,v):x,s=X,S
            else:
                G=A.copy();G[i]^=1<<j
                for s in ds:
                    if s&((1<<i)|(1<<j)):continue
                    x=reach(G,i,s)
                    if not x>>j&1:break
                else:
                    bad.append(e);continue
            heavy[e]=x,s
        y=full^(x|s)
        assert s.bit_count()==2 and not x&s and x>>i&1 and y>>j&1
        assert [(p,q) for p in bits(x) for q in bits(A[p]&y)]==[e]
        W[e]=x,s
    for ((i,j),(x,s)),((p,q),(xx,ss)) in combinations(heavy.items(),2):
        assert j!=q or not x&xx
        assert i!=p or not (full^(x|s))&(full^(xx|ss))
    print("verified t",t,"rows",A,"deletions",len(ds),"arc count",len(arcs),
          "critical heavy [i,j,X,S]",[(*e,*w) for e,w in heavy.items()],
          "dispensable",bad,flush=True)
    if not bad:print("COUNTEREXAMPLE every arc witness",[(*e,*w) for e,w in W.items()],flush=True)
    return W,heavy,bad

# Walk through strongly 3-connected realizations. A deletion is accepted only
# when its endpoints remain joined after every possible two-vertex deletion.
cpp=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using U=unsigned;
const U NONE=1u<<30;
int n,f[24],u,v;vector<int>E;mt19937 rng(261014979);
int rr(int n){return rng()%n;}
int pop(U x){return __builtin_popcount(x);}
int idx(U x){return __builtin_ctz(x);}
double ran(){return double(rng())/4294967296.;}
struct G{array<U,24>a{},b{};array<int,81> count{};};
int key(int i,int j){return 9*f[i]+f[j];}
void add(G&g,int i,int j){g.a[i]|=1u<<j;g.b[j]|=1u<<i;++g.count[key(i,j)];}
void del(G&g,int i,int j){g.a[i]^=1u<<j;g.b[j]^=1u<<i;--g.count[key(i,j)];}
U path(const G&g,int i,int j,U s,bool need){
    U layers[25];int k=0;U front=1u<<i,seen=front|s;
    while(!(front&(1u<<j))){
        layers[k++]=front;U z=0;
        for(U m=front;m;m&=m-1)z|=g.a[idx(m)];
        front=z&~seen;if(!front)return NONE;seen|=front;
    }
    if(!need)return 0;
    U z=0;
    for(int h=k-1;h>0;--h){j=idx(layers[h]&g.b[j]);z|=1u<<j;}
    return z;
}
bool disp(const G&g,int i,int j){
    U p=path(g,i,j,0,true);if(p==NONE)return false;
    for(;p;p&=p-1){
        U b=p&-p,q=path(g,i,j,b,true);if(q==NONE)return false;
        for(;q;q&=q-1)if(path(g,i,j,b|(q&-q),false)==NONE)return false;
    }
    return true;
}
struct St{G g;vector<int>bad,dual;int h=0,m=0;};
St score(G g){
    St s;s.g=g;
    for(int i=0;i<n;++i){
        int d=pop(g.a[i]);s.m+=d;
        if(d==3 && pop(g.b[i])==3)s.dual.push_back(i);
        if(d<4)continue;
        for(U m=g.a[i];m;m&=m-1){
            int j=idx(m);if(pop(g.b[j])<4)continue;
            ++s.h;if(i==u&&j==v)continue;
            del(g,i,j);bool ok=disp(g,i,j);add(g,i,j);
            if(ok)s.bad.push_back(i*24+j);
        }
    }
    return s;
}
int main(){
    int sec,ne;cin>>n>>u>>v>>sec;for(int i=0;i<n;++i)cin>>f[i];
    cin>>ne;for(int k=0;k<ne;++k){int i,j;cin>>i>>j;E.push_back(i*24+j);}
    G g;for(int i=0;i<n;++i){U m;cin>>m;for(;m;m&=m-1)add(g,i,idx(m));}
    St best=score(g),cur=best,local=best;long long it=0;
    auto clock0=chrono::steady_clock::now();
    for(;;++it){
        if((it&255)==0 && chrono::duration<double>(chrono::steady_clock::now()-clock0).count()>sec)break;
        int phase=it%2400;static double w=1.5,temperature=1;
        if(!phase){
            if(rr(5))cur=best;
            local=cur;w=.8+ran()*2.9;temperature=.75+ran()*1.25;
        }
        auto val=[&](const St&s){return s.bad.size()+w*s.dual.size()+.021*s.m-.018*(s.h-int(s.bad.size()));};
        G h=cur.g;
        int target=cur.bad.empty()?-1:cur.bad[rr(cur.bad.size())];
        int na=ran()<.82?1:0;if(ran()<.12)++na;
        int nd=1+(ran()<.25);if(ran()<.13)nd=0;
        vector<int>inserted;
        for(int z=0;z<na;++z){
            int win=-1;double rank=-1;
            for(int k=0;k<14;++k){
                int e=E[rr(E.size())],i=e/24,j=e%24;if(h.a[i]>>j&1)continue;
                double r=ran()*2;
                if(pop(h.a[i])==3&&pop(h.b[i])==3)r+=1.3;
                if(pop(h.a[j])==3&&pop(h.b[j])==3)r+=1.3;
                if(target>=0 && (i==target/24||j==target%24))r+=.8;
                if(r>rank){rank=r;win=e;}
            }
            if(win>=0){add(h,win/24,win%24);inserted.push_back(win);}
        }
        for(int z=0;z<nd;++z){
            vector<int>opts;
            for(int e:E){
                int i=e/24,j=e%24;
                if(!(h.a[i]>>j&1)||(i==u&&j==v)||pop(h.a[i])<=3+(i==u)
                    ||pop(h.b[j])<=3+(j==v)||(f[i]!=f[j]&&h.count[key(i,j)]==1)
                    ||find(inserted.begin(),inserted.end(),e)!=inserted.end())continue;
                opts.push_back(e);
            }
            shuffle(opts.begin(),opts.end(),rng);
            if(z==0 && target>=0 && ran()<.48){
                auto p=find(opts.begin(),opts.end(),target);
                if(p!=opts.end())iter_swap(p,opts.begin());
            }
            for(int e:opts){
                int i=e/24,j=e%24;
                del(h,i,j);if(disp(h,i,j))break;add(h,i,j);
            }
        }
        if(h.a==cur.g.a)continue;
        St nx=score(h);
        if(nx.dual.empty() && (nx.bad.size()<best.bad.size() ||
           (nx.bad.size()==best.bad.size()&&nx.h>best.h))){
            best=nx;if(best.bad.empty())break;
        }
        auto temp=.09+temperature*(1.-phase/2400.);
        double change=val(nx)-val(cur);
        if(change<=0 || ran()<exp(-change/temp))cur=nx;
        if(val(cur)<val(local))local=cur;
        if(phase%480==479 && ran()<.55)cur=local;
    }
    cout<<it<<" "<<best.bad.size()<<" "<<best.h;
    for(int i=0;i<n;++i)cout<<" "<<best.g.a[i];cout<<"\n";
}
'''
with TemporaryDirectory() as td:
    cc=shutil.which("g++") or shutil.which("clang++")
    exe=None
    if cc:
        src=Path(td)/"walk.cpp";src.write_text(cpp);exe=Path(td)/"walk"
        subprocess.run([cc,"-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
    for t,sec in ((2,36),(3,66)):
        f,u,v,X,S,E=setup(t)
        if exe:
            inp=[len(f),u,v,sec,*f,len(E),*(z for e in E for z in e),*initial[t]]
            result=list(map(int,subprocess.check_output([str(exe)],input=" ".join(map(str,inp)),
                                                         text=True,timeout=sec+12).split()))
            it,b,h,*A=result;initial[t]=A
            print("walk t",t,"moves attempted",it,"best observed dispensable/total heavy",b,h,flush=True)
        W,H,B=verify(t,initial[t])
        if exe:assert (len(B),len(B)+len(H))==(b,h)
        if not B:raise SystemExit

# Unrestricted roles and unrestricted location of additions at t=3.
# At radius b, ANY old arcs may be deleted, and at most b new arcs added.
# Both sides are variables for every potential heavy arc, with endpoint packing.
t=3;A=initial[t];f,u,v,X,S,E=setup(t);n=len(f);full=(1<<n)-1
pool=IDPool();V=pool.id;F=[];put=F.append
a={e:V() for e in E};o=[V() for i in f];d=[V() for i in f]
def cm(xs,k,lower=False,guard=()):
    xs=list(xs)
    if lower and k<=0 or not lower and k>=len(xs):return
    if lower and k>len(xs) or not lower and k<0:put(list(guard));return
    F.extend(list(guard)+cl for cl in
             (CardEnc.atleast if lower else CardEnc.atmost)(xs,k,vpool=pool).clauses)
for i in range(n):
    for flag,xs in ((o[i],[a[e] for e in E if e[0]==i]),(d[i],[a[e] for e in E if e[1]==i])):
        cm(xs,3,True);cm(xs,3,guard=[flag]);cm(xs,4,True,[-flag])
    put([o[i],d[i]])
for g,row in enumerate(seed):
    for b in bits(row):put([a[i,j] for i,j in E if (f[i],f[j])==(g,b)])
L={};R={}
for e,ab in a.items():
    i,j=e;z=V()
    for b in (ab,o[i],d[j]):put([-z,b])
    put([z,-ab,-o[i],-d[j]])
    l=L[e]=[V() for k in f];y=R[e]=[V() for k in f];s=[V() for k in f]
    put([-z,l[i]]);put([-z,y[j]])
    for k in range(n):
        put([-z,l[k],y[k],s[k]])
        for b,c in combinations((l[k],y[k],s[k]),2):put([-b,-c])
        for b in (l[k],y[k],s[k]):put([-b,z])
        if e==(u,v):put([l[k] if X>>k&1 else s[k] if S>>k&1 else y[k]])
        if (i,k) in a and (k,j) in a:put([-z,-a[i,k],-a[k,j],s[k]])
    cm(s,2)
    for (p,q),bb in a.items():
        if (p,q)==e:continue
        if p==i:put([-bb,-y[q]])
        elif q==j:put([-bb,-l[p]])
        else:put([-bb,-l[p],-y[q]])
    put([-z]+[l[k] for k in range(n) if k!=j and (i,k) in a])
    put([-z]+[y[k] for k in range(n) if k!=i and (k,j) in a])
for eps,side in ((0,R),(1,L)):
    for i in range(n):
        es=[e for e in E if e[eps]==i]
        for k in range(n):cm([side[e][k] for e in es],1)

# Precompute forbidden unions of three internally disjoint alternative paths.
# These negative clauses need no role guards and remain valid throughout the ball.
rng=random.Random(14979);packs=set()
def random_path(rows,i,j,s):
    x=z=1<<i;layers=[]
    while not z>>j&1:
        layers.append(z);m=0
        for k in bits(z):m|=rows[k]
        z=m&~(x|s)
        if not z:return None
        x|=z
    path=[j]
    for layer in reversed(layers):
        path.append(rng.choice([k for k in bits(layer) if rows[k]>>path[-1]&1]))
    return path[::-1]
for z in range(32):
    G=A.copy()
    if z:
        for i,j in E:
            if rng.randrange(9)==0:G[i]|=1<<j
    for i,row in enumerate(G):
        if row.bit_count()<4:continue
        for j in bits(row):
            if sum(rr>>j&1 for rr in G)<4:continue
            G[i]^=1<<j
            for _ in range(5):
                s=0;es=[a[i,j]]
                for k in range(3):
                    path=random_path(G,i,j,s)
                    if path is None:break
                    s|=sum(1<<b for b in path[1:-1])
                    es.extend(a[p,q] for p,q in zip(path,path[1:]))
                else:packs.add(tuple(sorted(es)))
            G[i]^=1<<j
F.extend([-b for b in cl] for cl in sorted(packs))
newvars=[a[i,j] for i,j in E if not A[i]>>j&1]
with ITotalizer(lits=newvars,ubound=12,top_id=pool.top) as enc:
    rhs=list(enc.rhs);F.extend(enc.cnf.clauses)
print("joint t=3 forward-radius search; forbidden packs",len(packs),"base rows",A,flush=True)
start=monotonic()
with Solver(name="g4",bootstrap_with=F) as solver:
    exhausted=-1
    for radius in range(13):
        remaining=151-(monotonic()-start)
        if remaining<=0:break
        timer=Timer(remaining,solver.interrupt);solver.clear_interrupt();timer.start()
        try:
            while True:
                res=solver.solve_limited(assumptions=[-rhs[radius]],expect_interrupt=True)
                if res is not True:break
                model=set(solver.get_model())
                G=[sum(1<<j for (p,j),b in a.items() if p==i and b in model) for i in range(n)]
                assert sum((row&~old).bit_count() for row,old in zip(G,A))<=radius
                B=[sum(1<<i for i,row in enumerate(G) if row>>j&1) for j in range(n)]
                new=set()
                for k in range(3):
                    for ds in combinations(range(n),k):
                        s=sum(1<<x for x in ds);rem=full^s;root=(rem&-rem).bit_length()-1
                        for flip,g in enumerate((G,B)):
                            x=reach(g,root,s);y=rem^x
                            if not y:continue
                            if flip:x,y=y,x
                            new.add(tuple(b for (p,q),b in a.items() if x>>p&1 and y>>q&1))
                if not new:
                    W,H,bad=verify(t,G);assert not bad
                    raise SystemExit
                for cl in new:solver.add_clause(cl)
        finally:timer.cancel();timer.join()
        print("radius",radius,"result",res,"elapsed",round(monotonic()-start,2),
              "conflicts",solver.accum_stats()["conflicts"],flush=True)
        if res is None:break
        assert res is False
        exhausted=radius
    print("largest fully excluded addition radius",exhausted,flush=True)
```
