```python
import itertools as it, math, random, time, tempfile, subprocess, shutil
from pathlib import Path
from threading import Timer
from collections import Counter
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

seed = int("80848680b2d21a4a5b52d94b6296c696c0b49fd2d825a4fb5a4f02d27d3f48007b40007964003f48000",16)
def decode(n,m):
    a=np.zeros((n,n),dtype=bool)
    for k,(i,j) in enumerate(it.combinations(range(n),2)):
        a[i,j]=a[j,i]=bool(m>>k&1)
    return a
def encode(a):
    return sum(int(a[i,j])<<k for k,(i,j) in enumerate(it.combinations(range(len(a)),2)))
def ap(a,k=14):
    b=np.triu(~a,1); X=b.astype(np.int64)
    for h in range(2,k):
        X=b*((X.cumsum(0)-X) if h%2==0 else (X[:,::-1].cumsum(1)[:,::-1]-X))
    return int(X.sum())
def cert(a):
    tr=sum(a[i,j] and a[i,k] and a[j,k] for i,j,k in it.combinations(range(len(a)),3))
    print("CERT n,red,degree histogram,tri,AP13,AP14,mask:",len(a),int(a.sum()//2),
          sorted(Counter(map(int,a.sum(1))).items()),int(tr),ap(a,13),ap(a),hex(encode(a)),flush=True)
    return tr==0 and ap(a)==0

base=decode(27,seed); classes={}
for i,row in enumerate(base):classes.setdefault(row.tobytes(),[]).append(i)
reps=[x[0] for x in classes.values()]; q=base[np.ix_(reps,reps)]
print("SEED quotient (part size: neighbouring zero-based parts)",
      [(len(x),list(map(int,np.flatnonzero(q[i])))) for i,x in enumerate(classes.values())],flush=True)

# Search for good phases for BOTH degree instances. Maintain triangle-freeness
# exactly; the objective is the exact number of left-first AP14 embeddings.
cpp=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <random>
using namespace std;
using U=uint32_t; using G=array<U,32>;
mt19937 mt(314159);
int ri(int n){return mt()%n;}
double roll(){return (mt()+.5)/4294967296.;}
U bit(int i){return U(1)<<i;}
int pick(U v){int k=ri(__builtin_popcount(v));while(k--)v&=v-1;return __builtin_ctz(v);}
int score(const G &a){
    int f[32][32]={};
    for(int i=0;i<32;i++)for(int j=i+13;j<32;j++)f[i][j]=!(a[i]&bit(j));
    for(int k=2;k<=13;k++){
        if(!(k&1)){
            int col[32]={};
            for(int i=k/2-1;i<32;i++)for(int j=i+14-k;j<=31-(k-1)/2;j++){
                int old=f[i][j];f[i][j]=(a[i]&bit(j))?0:col[j];col[j]+=old;
            }
        }else{
            for(int i=k/2;i<32;i++){
                int s=0;
                for(int j=32-(k-1)/2;j>=i+14-k;j--){
                    int old=f[i][j];f[i][j]=(a[i]&bit(j))?0:s;s+=old;
                }
            }
        }
    }
    int s=0;for(int i=6;i<32;i++)for(int j=i+1;j<=25;j++)s+=f[i][j];return s;
}
void sw(G &a,int i,int j){
    if(i==j)return;
    swap(a[i],a[j]);U b=bit(i)|bit(j);
    for(U &r:a)if(((r>>i)^(r>>j))&1)r^=b;
}
void replaceN(G &a,int i,U ns){
    U dif=a[i]^ns;while(dif){int h=__builtin_ctz(dif);dif&=dif-1;a[h]^=bit(i);}a[i]=ns;
}
void reassign(G &a,int i,int j){
    U ns=a[j]&~bit(i);
    if(ri(4)!=0){
        if(ri(4)==0)ns=0;else {int c=1+ri(6);while(ns&&c--)ns&=~bit(pick(ns));}
        U av=~(ns|bit(i));for(U t=ns;t;t&=t-1)av&=~a[__builtin_ctz(t)];
        while(av){int h=pick(av);ns|=bit(h);av&=~(bit(h)|a[h]);}
    }
    replaceN(a,i,ns);
}
int main(int argc,char **argv){
    int seconds=atoi(argv[1]); G small{};for(int i=0;i<27;i++)cin>>small[i];
    G best{};int bc=1000000000;auto start=chrono::steady_clock::now();
    for(int run=0;;run++){
        G a{};int w[32]={};
        if(run%5==1 && bc<1000000000){a=best;for(int k=0;k<4;k++)reassign(a,ri(32),ri(32));}
        else if(run%5==0||run%5==2){
            int extras[27]={};for(int m=0;m<5;m++)extras[ri(27)]++;
            int t=0;for(int i=0;i<27;i++)for(int j=0;j<=extras[i];j++)w[t++]=i;
            for(int i=0;i<32;i++)for(int j=0;j<32;j++)if(small[w[i]]&bit(w[j]))a[i]|=bit(j);
        }else{
            int h=2+ri(8),m=3*h-1;
            for(int i=0;i<32;i++)w[i]=i*m/32;
            for(int i=0;i<32;i++)for(int j=0;j<32;j++){int d=abs(w[i]-w[j]);if(d>=h&&d<2*h)a[i]|=bit(j);}
        }
        int sc=score(a),rc=sc;G rb=a;
        for(int iter=0;iter<20000;iter++){
            if(iter%512==0 && chrono::duration<double>(chrono::steady_clock::now()-start).count()>=seconds)goto done;
            if(iter%5000==0 && iter)a=rb,sc=rc;
            double temp=.006+.31*exp(-(iter%5000)/1020.);
            G b=a;int i=ri(32),j=ri(32),mode=ri(16);
            if(mode<5)sw(b,i,(mode<3)?min(31,i+1+ri(3)):j);
            else if(mode<7){
                int step=(i<j)?1:-1;while(i!=j){sw(b,i,i+step);i+=step;}
            }else if(mode<10)reassign(b,i,i);
            else reassign(b,i,j);
            if(a==b)continue;
            int n=score(b);
            if(n<bc){bc=n;best=b;if(n==0)goto done;}
            if(n<rc){rc=n;rb=b;}
            if(n<=sc||log((1.+n)/(1.+sc)) < -temp*log(roll()))a=b,sc=n;
        }
    }
    done: cout<<bc;for(U r:best)cout<<" "<<r;cout<<endl;
}
'''
rng=random.Random(274)
idx=sorted(list(range(27))+rng.sample(range(27),5))
hint=base[np.ix_(idx,idx)].copy()
if shutil.which("g++") or shutil.which("clang++"):
    with tempfile.TemporaryDirectory(prefix="ap14-hints-") as tmp:
        f=Path(tmp)/"search.cpp";f.write_text(cpp);exe=Path(tmp)/"search"
        subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-std=c++17","-O3",str(f),"-o",str(exe)],check=True)
        inp=" ".join(str(sum(int(b)<<j for j,b in enumerate(row))) for row in base)
        out=subprocess.run([str(exe),"115"],input=inp,text=True,capture_output=True,check=True,timeout=125)
        z,*rows=map(int,out.stdout.split())
        hint=np.array([[bool(r>>j&1) for j in range(32)] for r in rows])
        assert len(rows)==32 and np.array_equal(hint,hint.T) and not hint.diagonal().any()
        print("PHASE independent AP check",z,ap(hint),flush=True)
        assert z==ap(hint)
else:
    print("No C++ compiler: using seed expansion for phases",flush=True)
if cert(hint):sys_exit=True
else:sys_exit=False

def ordered(d):
    p=IDPool(); c=[]
    E={(i,j):p.id() for i,j in it.combinations(range(32),2)}
    for i,j,k in it.combinations(range(32),3):c.append([-E[i,j],-E[i,k],-E[j,k]])
    F={}
    for k in range(1,14):
        for i,j in E:
            if i>=k//2 and j<=31-(k-1)//2 and j-i>=14-k:
                F[k,i,j]=p.id() if k>1 else 0
    for (k,i,j),v in F.items():
        if k>1:
            same=(k,i,j-1) if k%2 else (k,i+1,j)
            if same in F:c.append([-v,F[same]])
        clause=([-v] if k>1 else [])+[E[i,j]]
        if k==13:c.append(clause)
        else:
            nxt=(k+1,i+1,j) if k%2 else (k+1,i,j-1)
            if nxt in F:c.append(clause+[F[nxt]])
    roots=[]
    for i in range(32):
        es=[E[min(i,j),max(i,j)] for j in range(32) if i!=j]
        c.extend(CardEnc.atmost(es,d,vpool=p,encoding=EncType.seqcounter).clauses)
        if d==13 or i<5:
            r=p.id();roots.append(r)
            c.extend([[-r]+cl for cl in CardEnc.atleast(es,d,vpool=p,encoding=EncType.seqcounter).clauses])
    c.append(roots)
    return p,E,c

def satrun(d,hint,seconds):
    p,E,c=ordered(d)
    s=Solver(name="g4",bootstrap_with=c)
    print("EXACT SAT degree/vars/clauses",d,p.top,len(c),flush=True)
    start=time.monotonic(); results=Counter()
    try:
        # Keep the ordered complement of a small vertex deletion as a
        # partial phase. Unpinned vertices can change every incident edge.
        order=list(range(32)); hitting=[]
        while ap(hint[np.ix_(order,order)]):
            h=min(order,key=lambda i:ap(hint[np.ix_([x for x in order if x!=i],[x for x in order if x!=i])]))
            order.remove(h);hitting.append(h)
        print("AP14 hitting vertices (one-based)",[x+1 for x in hitting],flush=True)
        s.set_phases([v if hint[i,j] else -v for (i,j),v in E.items()])
        for t in it.count():
            rem=seconds-(time.monotonic()-start)
            if rem<=0:break
            ass=[];mode=t%9
            if mode:
                free=set(hitting if mode<7 else [])
                free.update(rng.sample([x for x in range(32) if x not in free],
                                       min(32-len(free),rng.choice([3,5,8,11,14]))))
                for (i,j),v in E.items():
                    if i in free or j in free:continue
                    if hint[i,j] and rng.random()<(.97 if mode%2 else .75):ass.append(v)
                    elif not hint[i,j] and mode%3==0:ass.append(-v)
            timer=Timer(min(rem,2.2 if ass else 8),s.interrupt);timer.start()
            try:ans=s.solve_limited(assumptions=ass,expect_interrupt=True)
            finally:timer.cancel();timer.join();s.clear_interrupt()
            results["restricted" if ass else "global",str(ans)]+=1
            if ans:
                pos=set(s.get_model())
                a=np.zeros_like(hint)
                for (i,j),v in E.items():a[i,j]=a[j,i]=v in pos
                assert int(a.sum(1).max())==d and cert(a)
                return True
            if ans is False and not ass:
                print("GLOBAL UNSAT needs independent proof",d,flush=True);break
        print("RESULT",d,dict(results),"conflicts",s.accum_stats()["conflicts"],flush=True)
    finally:s.delete()
    return False
if not sys_exit:
    for d in (13,12):
        if satrun(d,hint,66):break
```
