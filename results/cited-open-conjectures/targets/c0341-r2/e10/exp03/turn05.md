```python
import base64, ctypes as C, itertools as it, os, random, subprocess, tempfile
from time import monotonic
from collections import Counter
start=monotonic()
prior="""00aO413)PN08l{`1_0sXD+9u@0Tv1r5<q|wlsG~j0dy$<06;VV0D%AifI$um;E_>>grKDR0%q7N1rbm{sz5?#-iH7b2tW}i3{WHh!w{Ls0KFzcE^szD_aOMGp;IIq2%<&q1ptH%0HE(P4}ch83=GBrV=4dupkV?^2+#}wPzXQ>tST^FOkcX(Vo7Smh7`>!c+A}FBmfA2z$uzakuakF$v=mDF;RGozx}Alou6hL5LRad<)N(PLLp$pG%0J~M2NovsDY2`yaV8bsuBob69|C7CbU2BmJKab41}qhud^CTfdNEHhB}KoW8R;|J1F^FnvAv!R0LjuH8KK5AqoR=wD=t$0+bRUhZ+h4rj!>TP##tV002NB1ft1+k^}@80|1}^0RR961b_q(5hXE*0Gd?*!73&Ysi*Xy>bNR94Q2s>8By$|1b{PfBf$2#sc|8_LO>*uGJtW|3(RYUAix+U*hG^GSYy<vi3!XBF|Iv$K)?zV;u1nTO9dd;=T%H4J-~+MJB$n{f$z2|8(~mYBLMFsqzdVy!580u3?#MLFD|Lddj_UzORZ_Q-_^Sd&ng7Sc6JA2Zd3p`NS*n`7z{5_-l=m700IC)1TG|i4gfNUw9y6oL_&ro*h2H37z6~F93&RXDBB{yQiRPG)vsodn1ct9O~y);Ct?)imM}{W%1E$>Ppu#-eE|S5z?23yWfiee`>6lJ2vaagVgL*RsH-kOfMKcJ0Fa;p03boi8Gs_SAOJYJIB$anH8BLFg6;(<CJ+JuAb<b_1YiIF00"""
covered=int.from_bytes(base64.b85decode(prior),"little")
assert covered.bit_count()==1790
src=r'''
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cassert>
#include <vector>
#include <unordered_set>
using W=uint64_t;
using Clock=std::chrono::steady_clock;
constexpr int N=47,B=19;
constexpr W ALL=(1ULL<<N)-1,ALT=0x5555555555555555ULL;
inline W bit(int v){return 1ULL<<v;}
inline int pc(W z){return __builtin_popcountll(z);}
inline int lo(W z){return __builtin_ctzll(z);}
inline int cap(W z){return std::min(pc((z|(z>>1))&ALT),pc(((z<<1)|z)&ALT));}
struct State{W h[N],p[2][N];};
struct Lit{int p,u,v;};
static State base;
static W nx[N][N][N],seed[N];
static std::vector<W> memory;
static std::unordered_set<W> seen;
static std::vector<Lit> order,chosen,answer;
static long long cnt[8];
static int budget,mode;
static Clock::time_point deadline;
inline void add(W*a,int u,int v){a[u]|=bit(v);a[v]|=bit(u);}
inline void del(W*a,int u,int v){a[u]&=~bit(v);a[v]&=~bit(u);}
inline W join(const W*a,W z){W r=0;while(z){r|=a[lo(z)];z&=z-1;}return r;}
static void take(State&s,Lit l){
    int u=l.u,v=l.v,p=l.p;
    add(s.h,u,v);del(s.p[0],u,v);del(s.p[1],u,v);
    for(int w=0;w<N;w++)s.p[p][w]&=nx[u][v][w];
}
static void filter(State&s){
    W two[N];
    for(int u=0;u<N;u++)two[u]=join(s.h,s.h[u]);
    for(int u=0;u<N;u++){
        W good=~join(two,two[u]);s.p[0][u]&=good;s.p[1][u]&=good;
    }
}
static W ind(const W*a,W q,int k){
    if(cap(q)<k)return 0;
    if(k==1)return q&-q;
    int vs[N],bounds[N],num=0,t=0;
    for(W left=q;left;){
        ++t;
        for(W z=left;z;){
            int v=lo(z);vs[num]=v;bounds[num++]=t;
            left^=bit(v);z&=left&a[v];
        }
    }
    while(num){
        --num;if(bounds[num]<k)return 0;
        int v=vs[num];q^=bit(v);
        W r=ind(a,q&~a[v],k-1);
        if(r)return r|bit(v);
    }
    return 0;
}
static W uniontest(const State&s){
    W u[N];for(int i=0;i<N;i++)u[i]=s.h[i]|s.p[0][i]|s.p[1][i];
    return ind(u,ALL,B);
}
static void save(W I){
    if(memory.size()<64000&&seen.insert(I).second)memory.push_back(I);
}
static int score(const State&s,W I,int bound){
    int c=0;
    for(W z=I;z;){
        int u=lo(z);z&=z-1;
        if(s.h[u]&z)return 10000;
        c+=pc(s.p[0][u]&z)+pc(s.p[1][u]&z);
        if(c>=bound)return 10000;
    }
    return c;
}
static void improve(const State&s,W q,W free,W I,int k,int cost,int& best,W& win){
    if(--budget<=0)return;
    while(q&&cap(q)>=k){
        if(cost+std::max(0,k-cap(q&free))>=best)return;
        W h=q&-q;q-=h;int u=lo(h);
        int c=cost+pc(s.p[0][u]&I)+pc(s.p[1][u]&I);
        if(c>=best)continue;
        if(k==1){best=c;win=I|h;}
        else improve(s,q&~s.h[u],free&~(s.p[0][u]|s.p[1][u]),I|h,k-1,c,best,win);
        if(best<=2||budget<=0)return;
    }
}
// A rejected literal supplies an exact 19-set independent even in the
// union of all edges remaining after that literal is made mandatory.
static int probe(State&s,int depth){
    int passes=depth==0?8:2;
    for(int rep=0;rep<passes;rep++){
        int erased=0;
        for(Lit l:order){
            if(!(s.p[l.p][l.u]&bit(l.v)))continue;
            if((++cnt[2]&255)==0&&Clock::now()>=deadline)return -1;
            State t=s;take(t,l);filter(t);
            W I=uniontest(t);
            if(I){
                save(I);del(s.p[l.p],l.u,l.v);++erased;++cnt[3];
            }
        }
        if(!erased)break;
        W I=uniontest(s);
        if(I){save(I);++cnt[4];return 0;}
    }
    return 2;
}
static int dfs(State&s,int depth){
    ++cnt[0];if(Clock::now()>=deadline)return -1;
    filter(s);
    W I=uniontest(s);if(I){save(I);++cnt[1];return 0;}
    if(depth<=mode){int r=probe(s,depth);if(r!=2)return r;}
    int best=10000;
    W win=0;
    for(W x:seed){int v=score(s,x,best);if(v<best){best=v;win=x;}}
    for(int i=memory.size()-1,lim=0;i>=0&&lim<320;i--,lim++){
        int v=score(s,memory[i],best);if(v<best){best=v;win=memory[i];}
    }
    if(!win){win=ind(s.h,ALL,B);if(!win){answer=chosen;return 1;}best=score(s,win,10000);}
    if(best>2){budget=depth<2?50000:2800;improve(s,ALL,ALL,0,B,0,best,win);}
    save(win);
    std::vector<Lit> opts;
    for(W z=win;z;){
        int u=lo(z);z&=z-1;
        for(int p=0;p<2;p++)for(W y=s.p[p][u]&z;y;y&=y-1)opts.push_back({p,u,lo(y)});
    }
    assert((int)opts.size()==best);
    std::sort(opts.begin(),opts.end(),[](Lit a,Lit b){
        return std::min(a.v-a.u,N-a.v+a.u)>std::min(b.v-b.u,N-b.v+b.u);
    });
    for(Lit l:opts){
        State t=s;take(t,l);chosen.push_back(l);
        int r=dfs(t,depth+1);
        chosen.pop_back();if(r!=0)return r;
        del(s.p[l.p],l.u,l.v);
    }
    return 0;
}
extern "C" void init(){
    for(int u=0;u<N;u++){
        add(base.h,u,(u+1)%N);
        for(int c=0;c<N;c++)if((c-B*u%N+N)%N<B)seed[c]|=bit(u);
        for(int v=u+1;v<N;v++){
            int d=std::min(v-u,N-v+u);
            if(d!=1&&d!=2&&d!=4)for(int p=0;p<2;p++){add(base.p[p],u,v);order.push_back({p,u,v});}
            for(int w=0;w<N;w++){
                W z=ALL;if(w!=u&&w!=v)for(int x=0;x<N;x++)
                    if(x!=u&&x!=v&&(u<w&&w<v)!=(u<x&&x<v))z&=~bit(x);
                nx[u][v][w]=z;
            }
        }
    }
    std::stable_sort(order.begin(),order.end(),[](Lit a,Lit b){
        return std::min(a.v-a.u,N-a.v+a.u)>std::min(b.v-b.u,N-b.v+b.u);
    });
}
extern "C" int run(int mask,int ms,int pm,long long* counts,int* out){
    State s=base;mode=pm;seen.clear();memory.clear();chosen.clear();
    for(int p=0;p<2;p++)for(int i=1;i<=8;i++)if(mask&(1<<(8*p+i-1))){
        int u=(p+N-i)%N,v=(p+4*i+1)%N;
        if(u>v)std::swap(u,v);Lit l={p,u,v};take(s,l);chosen.push_back(l);
    }
    std::fill(cnt,cnt+8,0);deadline=Clock::now()+std::chrono::milliseconds(ms);
    int r=dfs(s,0);std::copy(cnt,cnt+8,counts);
    if(r==1){out[0]=answer.size();int i=0;for(Lit l:answer)out[++i]=(l.p*N+l.u)*N+l.v;}
    return r;
}
'''
tmp=tempfile.TemporaryDirectory()
cpp=os.path.join(tmp.name,"test.cpp")
so=os.path.join(tmp.name,"test.so")
with open(cpp,"w") as f:f.write(src)
subprocess.run(["c++","-std=c++17","-O3","-march=native","-shared","-fPIC",cpp,"-o",so],check=True)
lib=C.CDLL(so);lib.init()
ll=C.c_longlong
stats=(ll*8)();out=(C.c_int*200)()
lib.run.argtypes=[C.c_int,C.c_int,C.c_int,C.POINTER(ll),C.POINTER(C.c_int)]
lib.run.restype=C.c_int
four=[sum(1<<i for i in t) for t in it.combinations(range(8),4)]
jobs=[x|(y<<8) for x in four for y in four]
idx={K:j for j,K in enumerate(jobs)}
old=[(p,tuple(sorted(((p-i)%47,(p+4*i+1)%47)))) for p in (0,1) for i in range(1,9)]
oldi={x:i for i,x in enumerate(old)}
maps=[[oldi.get((p^flip,tuple(sorted(((a+s*u)%47,(a+s*v)%47)))),-1)
       for p,(u,v) in old] for flip,s,a in it.product((0,1),(1,-1),range(47))]
def imagejobs(K):
    inds=[i for i in range(16) if K>>i&1]
    return {idx[sum(1<<g[i] for i in inds)] for g in maps if all(g[i]>=0 for i in inds)}
counts=Counter()
candidate=None
def solve(j,ms,depth):
    global covered,candidate
    r=lib.run(jobs[j],ms,depth,stats,out)
    counts["nodes"]+=stats[0];counts["probes"]+=stats[2];counts["literals removed"]+=stats[3]
    counts["probe refutations"]+=stats[4];counts[("excluded","candidate","timeout")[r if r>=0 else 2]]+=1
    if r==0:
        for i in imagejobs(jobs[j]):covered|=1<<i
    if r==1:
        pages=[[],[]]
        for x in out[1:out[0]+1]:
            p,u=divmod(x//47,47);v=x%47;pages[p].append((u,v))
        A=[(1<<((u+1)%47))|(1<<((u-1)%47)) for u in range(47)]
        for p,Q in enumerate(pages):
            assert sum(page==p and e in Q for page,e in old)>=4
            assert not any(a<c<b<d or c<a<d<b for (a,b),(c,d) in it.combinations(Q,2))
            for u,v in Q:A[u]|=1<<v;A[v]|=1<<u
        def step(z):
            y=0
            while z:
                h=z&-z;y|=A[h.bit_length()-1];z-=h
            return y
        og=47
        for u in range(47):
            z=1<<u
            for d in range(1,og):
                z=step(z)
                if d%2 and z>>u&1:og=d;break
        from functools import lru_cache
        @lru_cache(None)
        def number(z,k):
            if k==0:return 1
            if z.bit_count()<k:return 0
            h=z&-z
            return number(z^h,k)+number((z^h)&~A[h.bit_length()-1],k-1)
        alpha=next(k for k in range(23,0,-1) if number((1<<47)-1,k))
        assert alpha<19 and og>=7
        candidate=pages,og,alpha
rng=random.Random(47955)
for sec,ms,depth in [(55,190,0),(115,220,1),(190,420,1),(267,850,2)]:
    seq=list(range(4900));rng.shuffle(seq)
    for j in seq:
        if candidate or monotonic()>start+sec:break
        if not (covered>>j&1):solve(j,ms,depth)
    print("depth",depth,"budget",ms,"covered",covered.bit_count(),"/ 4900",
          dict(counts),"time",round(monotonic()-start,1),flush=True)
    if candidate or covered.bit_count()==4900:break
print("FINAL candidate",candidate,"cumulative coverage",covered.bit_count(),flush=True)
print("LEX4x4 covered b85:",base64.b85encode(covered.to_bytes(613,"little")).decode(),flush=True)
tmp.cleanup()
```
