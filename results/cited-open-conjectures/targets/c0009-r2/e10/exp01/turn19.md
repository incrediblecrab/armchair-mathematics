```python
import itertools as it
import math
import shutil
import subprocess
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path

# Every remaining 200-edge Wagner profile has a singleton class. Delete
# it and map the seven remaining classes onto C5, preserving blue edges.
# The resulting ordered C5 blow-up adds blue edges, so its order MUST
# avoid red 14-paths. Enumerate these 31-letter projections once, then
# lift by inserting the singleton and splitting the merged classes.
start = time.monotonic()
targets = [
    (1,5,2,6,5,1,5,7), (1,5,2,6,5,1,6,6),
    (1,5,3,5,5,1,6,6), (1,5,4,4,5,1,6,6),
    (1,5,5,1,7,2,4,7), (1,5,5,1,7,3,3,7),
    (1,5,6,1,6,2,4,7), (1,5,6,1,6,3,3,7),
    (1,5,6,1,6,4,2,7), (1,5,6,1,6,5,1,7)]
def wb(i,j): return 3 <= abs(i-j) <= 5
def cb(i,j): return abs(i-j) in (2,3)
for w in targets:
    deg=[sum(w[j] for j in range(8) if wb(i,j)) for i in range(8)]
    assert sum(a*b for a,b in zip(w,deg))==400 and max(deg)==13
    assert any(wb(i,j) and deg[i]==deg[j]==13 for i,j in it.combinations(range(8),2))

maps=[]
for tail in it.product(range(5), repeat=6):
    f=(-1,0)+tail
    if len(set(f))!=6:continue
    if all(not wb(i,j) or cb(f[i],f[j]) for i,j in it.combinations(range(1,8),2)):
        maps.append(f)
sym=[tuple((a+b*i)%5 for i in range(5)) for a in range(5) for b in (-1,1)]
options=defaultdict(dict)
for iw,w in enumerate(targets):
    for x in range(8):
        if w[x]!=1:continue
        for f0 in maps:
            f=tuple(f0[(i-x)%8] for i in range(8))
            ws=tuple(sum(w[i] for i in range(8) if f[i]==j) for j in range(5))
            ww,h=min((tuple(ws[z.index(i)] for i in range(5)),z) for z in sym)
            m=tuple(sum(1<<i for i in range(8) if f[i]>=0 and h[f[i]]==j) for j in range(5))
            # Choose just one homomorphism per projected weight tuple and
            # parent. Any one is necessary for every valid parent order.
            value=x,m
            if ww not in options[iw] or value<options[iw][ww]:options[iw][ww]=value
weights=sorted(set.union(*(set(v) for v in options.values())))
print("projection types and numbers of parents:",[(w,sum(w in v for v in options.values())) for w in weights],
      "homomorphisms per singleton with f(1)=0:",len(maps),flush=True)

src=r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
using B=unsigned char;using V=B __attribute__((vector_size(32)));
using W=std::array<B,64>;using U=unsigned long long;using Clock=std::chrono::steady_clock;
static Clock::time_point deadline;
static U tests,words,seeds,readwords,roots,assigns;
static int sz[8],plan[5],pre[5],singleton;
static B redlab[5]={17,3,6,12,24},un[256];
static FILE* file;
static W witness;
static inline V load(const B*p){V v;std::memcpy(&v,p,32);return v;}
static inline bool rankok(const W&w,const W&touch,int n,bool intersection){
    if((++tests&65535)==0&&Clock::now()>=deadline)throw 1;
    const V u=load(touch.data());V l=(u^u)+1,r=l;
    for(int d=1;d<n;d++){
        V y=__builtin_shufflevector(l,l,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,
                                          17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0);
        V v=u&load(w.data()+d),e=intersection?(v!=0):(v==0);
        V a=(r+1)&e,b=(y+1)&e;
        l=(y>a)?y:a;r=(r>b)?r:b;
        if(d>=13&&(l[0]>13||r[n-d-1]>13))return false;
    }
    return true;
}
static inline W ins(const W&w,int n,int pos,int k,B x){
    W t=w;std::memmove(t.data()+pos+k,t.data()+pos,n-pos);std::memset(t.data()+pos,x,k);return t;
}
static void gen(const W&,int,int);
struct Gaps{
    int n,h,cap[33]{},tail[34]{};
    void walk(const W&w,int g,int used){
        int x=plan[h];
        if(used==sz[x]){gen(w,n+used,h+1);return;}
        if(g>n||used+tail[g]<sz[x])return;
        int lo=std::max(0,sz[x]-used-tail[g+1]);
        if(!lo)walk(w,g+1,used);
        for(int k=std::max(1,lo);k<=std::min(sz[x]-used,cap[g]);k++){
            W v=ins(w,n+used,g+used,k,redlab[x]);
            if(used&&!rankok(v,v,n+used+k,true))break;
            walk(v,g+1,used+k);
        }
    }
};
static void gen(const W&w,int n,int h){
    if(h==5){
        B rec[31];
        for(int i=0;i<31;i++)rec[i]=std::find(redlab,redlab+5,w[i])-redlab;
        if(std::fwrite(rec,31,1,file)!=1)throw 4;
        if(++words>=1500000)throw 1;
        return;
    }
    Gaps g;g.h=h;g.n=n;int x=plan[h];
    for(int j=n;j>=0;j--){
        for(int k=1;k<=sz[x];k++){
            W v=ins(w,n,j,k,redlab[x]);
            if(!rankok(v,v,n+k,true))break;
            g.cap[j]=k;
        }
        g.tail[j]=g.tail[j+1]+g.cap[j];
    }
    if(g.tail[0]>=sz[x])g.walk(w,0,0);
}
static void census(){
    W w{};int n=0;
    for(int h=0;h<2;h++)for(int j=0;j<sz[plan[h]];j++)w[n++]=redlab[plan[h]];
    if(n!=13)throw 4;
    std::sort(w.begin(),w.begin()+n);
    do{
        if(std::lexicographical_compare(w.rend()-n,w.rend(),w.begin(),w.begin()+n))continue;
        seeds++;gen(w,n,2);
    }while(std::next_permutation(w.begin(),w.begin()+n));
}
static int counts[8];
static bool lift(W&w,W&u,int n){
    assigns++;
    int positions[32],candidates=0,mask=0,best=10000;
    for(int g=0;g<5;g++){
        int m=pre[g];if(!(m&(m-1)))continue;
        int live=0;
        for(int i=0;i<8;i++)if((m>>i&1)&&counts[i])live|=1<<i;
        int cnt=0;for(int j=0;j<n;j++)if(w[j]==m)cnt++;
        if(!cnt)continue;
        if(!live)return false;
        int score=100*__builtin_popcount((unsigned)live)+cnt;
        if(score<best){
            best=score;mask=m;candidates=live;int k=0;
            for(int j=0;j<n;j++)if(w[j]==m)positions[k++]=j;
        }
    }
    if(!mask){witness=w;return true;}
    if(!(candidates&(candidates-1))){
        int c=__builtin_ctz((unsigned)candidates),nr=0;
        for(int j=0;j<n;j++)if(w[j]==mask){
            w[j]=candidates;u[j]=un[candidates];nr++;
        }
        if(counts[c]!=nr)throw 4;
        counts[c]-=nr;
        bool ok=rankok(w,u,n,false)&&lift(w,u,n);
        counts[c]+=nr;
        for(int t=0;t<nr;t++){int j=positions[t];w[j]=mask;u[j]=un[mask];}
        return ok;
    }
    int j=positions[0];
    for(int t=candidates;t;t&=t-1){
        int bit=t&-t,i=__builtin_ctz((unsigned)bit);
        w[j]=bit;u[j]=un[bit];counts[i]--;
        bool ok=rankok(w,u,n,false)&&lift(w,u,n);
        counts[i]++;
        if(ok)return true;
    }
    w[j]=mask;u[j]=un[mask];return false;
}
static bool scan(){
    B rec[31];
    while(std::fread(rec,31,1,file)==1){
        readwords++;
        W a{},b{};
        for(int j=0;j<31;j++){a[j]=pre[rec[j]];b[j]=un[a[j]];}
        B x=1<<singleton;
        for(int g=0;g<=31;g++){
            W w=ins(a,31,g,1,x),u=ins(b,31,g,1,un[x]);
            if(!rankok(w,u,32,false))continue;
            roots++;std::copy_n(sz,8,counts);
            for(int i=0;i<32;i++)if(!(w[i]&(w[i]-1)))counts[__builtin_ctz((unsigned)w[i])]--;
            if(lift(w,u,32))return true;
        }
    }
    if(std::ferror(file))throw 4;
    return false;
}
int main(){
    for(int m=0;m<256;m++)for(int i=0;i<8;i++)if(m>>i&1)
        for(int j=0;j<8;j++)if(std::abs(i-j)>=3&&std::abs(i-j)<=5)un[m]|=1<<j;
    int mode,ms;char path[512];
    while(scanf("%d%d%511s",&mode,&ms,path)==3){
        tests=words=seeds=readwords=roots=assigns=0;
        deadline=Clock::now()+std::chrono::milliseconds(ms);
        int st=0;
        file=std::fopen(path,mode?"rb":"wb");if(!file)return 3;
        try{
            if(!mode){
                for(int i=0;i<5;i++)if(scanf("%d",sz+i)!=1)return 3;
                for(int i=0;i<5;i++)if(scanf("%d",plan+i)!=1)return 3;
                census();
            }else{
                for(int i=0;i<8;i++)if(scanf("%d",sz+i)!=1)return 3;
                if(scanf("%d",&singleton)!=1)return 3;
                for(int i=0;i<5;i++)if(scanf("%d",pre+i)!=1)return 3;
                if(scan())st=2;
            }
        }catch(int k){st=k;}
        if(std::fclose(file)||st==4)return 4;
        printf("%d %llu %llu %llu %llu %llu %llu",st,tests,seeds,words,readwords,roots,assigns);
        if(st==2){
            printf(" ");for(int j=0;j<32;j++)printf("%d",__builtin_ctz((unsigned)witness[j]));
        }
        puts("");fflush(stdout);
    }
}
"""

def bestplan(w):
    # Favor a large middle class in the first red three-class path.
    opts=[]
    for p in it.permutations(range(5)):
        a,b,c,d,e=p
        if w[a]+w[b]!=13 or cb(a,b) or cb(b,c) or not cb(a,c):continue
        score=(-w[b],-w[c],sum(w[i] for i in (a,b,c) if cb(d,i)),p)
        opts.append((score,p))
    return min(opts)[1]

def cert(p,w):
    assert tuple(p.count(i) for i in range(8))==w
    blue={(i,j) for i,j in it.combinations(range(32),2) if wb(p[i],p[j])}
    l,r={},{}
    for d in range(32):
        for i in range(32-d):
            j=i+d
            if not d:l[i,j]=r[i,j]=1;continue
            x,y=r[i,j-1],l[i+1,j]
            l[i,j],r[i,j]=(y,x) if (i,j) in blue else (max(y,x+1),max(x,y+1))
    tri=sum((i,j) in blue and (i,k) in blue and (j,k) in blue for i,j,k in it.combinations(range(32),3))
    mask=sum(1<<z for z,e in enumerate(it.combinations(range(32),2)) if e in blue)
    print("COUNTEREXAMPLE mask",hex(mask),"blue edges",len(blue),"red ranks",max(l.values()),max(r.values()),
          "blue triangles",tri,"/ 4960","order",p,flush=True)
    assert len(blue)==200 and not tri and max(max(l.values()),max(r.values()))<=13

with tempfile.TemporaryDirectory() as td:
    path=Path(td);(path/"lift.cpp").write_text(src)
    exe=str(path/"lift")
    subprocess.run([shutil.which("clang++") or shutil.which("g++"),"-O3","-march=native",
                    "-std=c++17",str(path/"lift.cpp"),"-o",exe],check=True)
    proc=subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    def run(*args):
        proc.stdin.write(" ".join(map(str,args))+"\n");proc.stdin.flush()
        out=proc.stdout.readline().split()
        assert len(out)>=7,out
        return tuple(map(int,out[:7])),out[7:]
    cat={};dead=set();hit=False
    for j,w in enumerate(weights):
        p=bestplan(w);filename=str(path/f"p{j}.bin")
        (st,tests,seeds,words,_,_,_),_=run(0,15000,filename,*w,*p)
        cat[w]=(st,words,filename)
        print("projected C5",w,"insertion order",p,"complete",st==0,"seed orders",seeds,
              "admissible projected orders",words,"rank tests",tests,flush=True)
    jobs=[]
    for i,w in enumerate(targets):
        for u,(x,m) in options[i].items():
            st,words,file=cat[u]
            effort=math.prod(math.factorial(sum(w[j] for j in range(8) if mask>>j&1))//
                             math.prod(math.factorial(w[j]) for j in range(8) if mask>>j&1) for mask in m)
            jobs.append((st,words*effort,words,i,u,x,m,file))
    done=set()
    for ms in (4500,16000,60000):
        for st,_,words,i,u,x,m,file in sorted(jobs):
            if time.monotonic()-start>=252 or hit:break
            if i in dead or (i,u) in done:continue
            limit=min(ms,max(1,int(1000*(252-time.monotonic()+start))))
            (code,tests,_,_,read,roots,nodes),ans=run(1,limit,file,*targets[i],x,*m)
            if code==0:
                done.add((i,u))
                if st==0:dead.add(i)
            elif code==2:
                cert(tuple(map(int,ans[0])),targets[i]);hit=True
            print("parent",i,"projection",u,"singleton",x,"status",
                  "EXCLUDED" if i in dead else ("PARTIAL","TIMEOUT","HIT")[code],
                  "projected words processed",read,"viable insertion gaps",roots,
                  "split nodes",nodes,"rank tests",tests,flush=True)
        if time.monotonic()-start>=252 or hit or len(dead)==len(targets):break
    print("newly excluded density-200 Wagner profiles",len(dead),"/ 10","indices",sorted(dead),
          "cumulative",16+len(dead),"/ 26","unresolved",[w for i,w in enumerate(targets) if i not in dead],
          "hit",hit,flush=True)
    proc.stdin.close();assert proc.wait()==0
```
