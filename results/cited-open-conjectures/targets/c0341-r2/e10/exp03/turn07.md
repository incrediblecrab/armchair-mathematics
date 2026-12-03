```python
import base64, ctypes as C, itertools as it, os, random, subprocess, tempfile
from time import monotonic
from collections import Counter
start=monotonic()
prior="""00ba_17R<~6>!b=XZ`>GzfbP9|Nr~{`|pC={Cm%T>;8KH1Y5L#;J>9CqsxB(?f-xO=eYj=|M&lY|C9gz@BjaQ|L?#a>-V$&|Nk#B<A4AD_W%D!{`<H8|9ktpvs?W8PyhG-FRq2ZZtMU5|DC(z|F7=*>;Fdtux|tVuJ|4hbF9_Q|7-XE?*IG$``vs0zyHs_|Ns5}|0nLT?Z4mu|Np!H{r~U(|NDLa|Np=L|NsC0^WXpX{r|7`<NbgAzx)6G|GEF?zwiI=|8MS|?>6}F|L>apzy1II-(UZ9{r~^}zxUt&xnFMX=l|dTZ{Pp_|N8m=zn%YIcfJ1o|Nra$^MAYl{`=o(zrMPq-~WG8@4bI>_}~A(!ujJr5B~4(yToodLx8`&F#;gf-1ncf|NVFV@BiPo`~Ux+?f?Jz|Ns8~&*riJfBXFJ|C|5+@8AFb?|=Wl|NZ~_zW@9C|KI!X`~Cmt-tYgv+~@!NxxfG4zrO$ff8;K`{=4u0PnU21|JVQT|NZyx|G)qJzwiHh|L@=b|8DPp{{Qd)`~Uy{|Nr;<f3N@l|Caar|NsC0|M&m@-~X=f{{MgX?_B@?|NsBr-|m0k{{R1fH}A^d5C1ort|<Qf|Ns5}^>+S$`+xV}zpp=;-*^B1zyEv0|M&m@_y70Tx&QzFf8YQ2cm6;7|MTnr?#cfD@Bild|9^M?-~a!=|KI=p|NsBbzu);?@_YaPsQ*9zjb-ouNB;NkcA#JS-GTT0au4|b{%^<D{k;Y3tN%TD|C{dsa=`@*jPL*e00"""
covered=int.from_bytes(base64.b85decode(prior),"little")
assert covered.bit_count()==3911
src=r'''
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <vector>
#include <unordered_set>
using W=uint64_t;
using Clock=std::chrono::steady_clock;
constexpr int N=47,B=19,MAX=1881,MW=(MAX+63)/64;
constexpr W ALL=(1ULL<<N)-1,ALT=0x5555555555555555ULL;
inline W bit(int v){return 1ULL<<v;}
inline int pc(W z){return __builtin_popcountll(z);}
inline int lo(W z){return __builtin_ctzll(z);}
// For each run of consecutive set bits, count alternate positions
// beginning at its first bit. This is alpha on the induced linear path.
inline int cap(W z){return pc(z&((z+(z&~(z<<1)&ALT))^ALT));}
inline W join(const W*a,W z){W q=0;while(z){q|=a[lo(z)];z&=z-1;}return q;}
inline void edge(W*a,int u,int v){a[u]|=bit(v);a[v]|=bit(u);}
inline W key(int a){return bit(a&63);}
struct Mask{W x[MW];};
struct Lit{int p,u,v;};
static int m,nw;
static Mask R[MAX],live,cut[640];
static int nc;
static Lit lit[MAX],olds[16];
static W rim[N],base[N],D[5][N],seed[N];
static std::unordered_set<W> seen;
static std::vector<int> chosen,answer;
static W salt=898414537ULL;
static long long counts[6];
static Clock::time_point deadline;
static W rnd(){salt^=salt<<13;salt^=salt>>7;return salt^=salt<<17;}
inline bool has(const Mask&a,int j){return a.x[j>>6]&key(j);}
inline void put(Mask&a,int j){a.x[j>>6]|=key(j);}
inline void del(Mask&a,int j){a.x[j>>6]&=~key(j);}
inline bool crosses(Lit a,Lit b){return a.p==b.p&&
    ((a.u<b.u&&b.u<a.v&&a.v<b.v)||(b.u<a.u&&a.u<b.v&&b.v<a.v));}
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
    }return 0;
}
static void upper(const W*h,const Mask&s,W*a){
    memcpy(a,h,N*sizeof(W));
    for(int w=0;w<nw;w++)for(W z=s.x[w];z;z&=z-1){
        Lit l=lit[64*w+lo(z)];edge(a,l.u,l.v);
    }
}
static void buildcut(W I,Mask&c){
    c={};
    for(int j=0;j<m;j++)if((I&bit(lit[j].u))&&(I&bit(lit[j].v)))put(c,j);
}
static void learn(W I){
    if(nc>=640||!seen.insert(I).second)return;
    buildcut(I,cut[nc++]);
}
static void setup(int K){
    memcpy(base,rim,sizeof(rim));
    for(int i=0;i<16;i++)if(K&(1<<i))edge(base,olds[i].u,olds[i].v);
    for(int u=0;u<N;u++){D[0][u]=bit(u);D[1][u]=base[u];}
    for(int d=2;d<=4;d++)for(int u=0;u<N;u++)D[d][u]=join(base,D[d-1][u]);
    m=0;
    for(int u=0;u<N;u++)for(int v=u+1;v<N;v++){
        if((D[4][u]|base[u])&bit(v))continue;
        for(int p=0;p<2;p++){
            Lit a={p,u,v};bool ok=true;
            for(int i=0;i<16;i++)if((K&(1<<i))&&crosses(a,olds[i])){ok=false;break;}
            if(ok)lit[m++]=a;
        }
    }
    assert(m<MAX);nw=(m+63)/64;live={};
    for(int j=0;j<m;j++){put(live,j);R[j]={};put(R[j],j);}
    for(int j=0;j<m;j++)for(int k=0;k<j;k++){
        Lit a=lit[j],b=lit[k];if(crosses(a,b)||(a.u==b.u&&a.v==b.v))continue;
        bool ok=true;
        for(int d=0;d<=3;d++)
            if(((D[d][a.u]&bit(b.u))&&(D[3-d][a.v]&bit(b.v)))||
               ((D[d][a.u]&bit(b.v))&&(D[3-d][a.v]&bit(b.u)))){ok=false;break;}
        if(ok){put(R[j],k);put(R[k],j);}
    }
    nc=0;seen.clear();chosen.clear();for(W x:seed)learn(x);
}
// If a and b coexist, every required clause must contain some c
// compatible with both. Enforce this simultaneously for all pairs.
static bool propagate(int first,int passes){
    for(int pass=0;pass<passes;pass++){
        int changed=0;
        for(int i=pass?0:first;i<nc;i++){
            int sz=0;int vs[350];
            for(int w=0;w<nw;w++)for(W z=cut[i].x[w]&live.x[w];z;z&=z-1)
                vs[sz++]=64*w+lo(z);
            if(!sz)return false;
            Mask any={};
            for(int j=0;j<sz;j++)for(int w=0;w<nw;w++)any.x[w]|=R[vs[j]].x[w];
            for(int w=0;w<nw;w++){changed|=bool(live.x[w]&~any.x[w]);live.x[w]&=any.x[w];}
            for(int w0=0;w0<nw;w0++)for(W rem=live.x[w0];rem;rem&=rem-1){
                int a=64*w0+lo(rem);Mask allowed={};
                for(int w=0;w<nw;w++){
                    W z=cut[i].x[w]&R[a].x[w]&live.x[w];
                    while(z){
                        int c=64*w+lo(z);z&=z-1;
                        for(int v=0;v<nw;v++)allowed.x[v]|=R[c].x[v];
                    }
                }
                for(int v=0;v<nw;v++){
                    changed|=bool(R[a].x[v]&~allowed.x[v]);R[a].x[v]&=allowed.x[v];
                }
                if(!has(R[a],a)){del(live,a);changed=1;}
            }
        }
        // Each directed deletion proves the same unordered incompatibility.
        for(int a=0;a<m;a++)for(int w=0;w<nw;w++){
            R[a].x[w]&=live.x[w];
            for(W z=R[a].x[w];z;z&=z-1){
                int b=64*w+lo(z);if(!has(R[b],a))del(R[a],b);
            }
        }
        if(!changed||Clock::now()>=deadline)break;
    }return true;
}
static int randomlit(const Mask&s){
    int at=rnd()%nw;
    for(int i=0;i<nw;i++){
        int w=(i+at)%nw;W z=s.x[w];if(!z)continue;
        int rot=rnd()%64;W t=z&(~0ULL<<rot);
        return w*64+lo(t?t:z);
    }return -1;
}
static void samples(int num){
    for(int rep=0;rep<num;rep++){
        Mask s=live;W h[N],a[N];memcpy(h,base,sizeof h);
        for(int d=0;d<7;d++){
            int j=randomlit(s);if(j<0)break;
            edge(h,lit[j].u,lit[j].v);
            for(int w=0;w<nw;w++)s.x[w]&=R[j].x[w];
            del(s,j);upper(h,s,a);
            W I=ind(a,ALL,B);
            if(I){learn(I);break;}
            if(d==6){I=ind(h,ALL,B);if(I)learn(I);}
        }
    }
}
static void shortfilter(const W*h,Mask&s){
    W two[N],four[N];for(int i=0;i<N;i++)two[i]=join(h,h[i]);
    for(int i=0;i<N;i++)four[i]=join(two,two[i]);
    for(int w=0;w<nw;w++)for(W z=s.x[w];z;z&=z-1){
        int j=64*w+lo(z);if(four[lit[j].u]&bit(lit[j].v))del(s,j);
    }
}
static int dfs(const W*h,Mask s,const Mask&picked,int depth){
    if((++counts[0]&31)==1&&Clock::now()>=deadline)return -1;
    shortfilter(h,s);
    int best=999;Mask win={};
    for(int pass=0;pass<2;pass++){
        int shrunk=0;
        for(int i=0;i<nc;i++){
            bool hit=false;int num=0;Mask f;
            for(int w=0;w<nw;w++){
                if(cut[i].x[w]&picked.x[w]){hit=true;break;}
                f.x[w]=cut[i].x[w]&s.x[w];num+=pc(f.x[w]);
            }
            if(hit)continue;
            if(num==0){++counts[1];return 0;}
            if(num<best){best=num;for(int w=0;w<nw;w++)win.x[w]=f.x[w];}
            if(num<=(depth<2?14:6)){
                Mask t={};
                for(int w=0;w<nw;w++)for(W z=f.x[w];z;z&=z-1){
                    int j=w*64+lo(z);
                    for(int v=0;v<nw;v++)t.x[v]|=R[j].x[v];
                }
                for(int w=0;w<nw;w++){shrunk|=bool(s.x[w]&~t.x[w]);s.x[w]&=t.x[w];}
            }
        }
        if(!shrunk)break;
    }
    W a[N];upper(h,s,a);W I=ind(a,ALL,B);
    if(I){learn(I);++counts[2];return 0;}
    if(best==999){
        I=ind(h,ALL,B);
        if(!I){answer=chosen;return 1;}
        learn(I);buildcut(I,win);
    }
    for(int w=0;w<nw;w++)win.x[w]&=s.x[w];
    for(int w=0;w<nw;w++)for(W z=win.x[w];z;z&=z-1){
        int j=w*64+lo(z);Mask t=s,p=picked;del(s,j);put(p,j);
        for(int v=0;v<nw;v++)t.x[v]&=R[j].x[v];
        del(t,j);W hh[N];memcpy(hh,h,sizeof hh);edge(hh,lit[j].u,lit[j].v);
        chosen.push_back(j);int r=dfs(hh,t,p,depth+1);chosen.pop_back();
        if(r!=0)return r;
    }return 0;
}
extern "C" void init(){
    for(int u=0;u<N;u++){
        edge(rim,u,(u+1)%N);
        for(int c=0;c<N;c++)if((c-B*u%N+N)%N<B)seed[c]|=bit(u);
    }
    for(int p=0;p<2;p++)for(int i=1;i<=8;i++){
        int u=(p+N-i)%N,v=(p+4*i+1)%N;olds[8*p+i-1]={p,std::min(u,v),std::max(u,v)};
    }
}
extern "C" int run(int K,int ms,long long*stat,int*out){
    deadline=Clock::now()+std::chrono::milliseconds(ms);setup(K);
    std::fill(counts,counts+6,0);int r=0;
    bool ok=propagate(0,3);
    for(int k=0;k<3&&ok;k++){
        int first=nc;samples(k==0?65:45);ok=propagate(first,3);
        if(Clock::now()>=deadline)break;
    }
    if(ok){Mask p={};r=dfs(base,live,p,0);}else counts[3]=1;
    counts[4]=nc;
    if(r==1){out[0]=answer.size();int t=0;for(int j:answer){
        auto a=lit[j];out[++t]=(a.p*N+a.u)*N+a.v;}}
    std::copy(counts,counts+6,stat);return r;
}
'''
tmp=tempfile.TemporaryDirectory()
cpp=os.path.join(tmp.name,"consistency.cpp");so=os.path.join(tmp.name,"consistency.so")
with open(cpp,"w") as f:f.write(src)
subprocess.run(["c++","-std=c++17","-O3","-march=native","-shared","-fPIC",cpp,"-o",so],check=True)
lib=C.CDLL(so);lib.init()
ll=C.c_longlong
stats=(ll*6)();out=(C.c_int*200)()
lib.run.argtypes=[C.c_int,C.c_int,C.POINTER(ll),C.POINTER(C.c_int)]
lib.run.restype=C.c_int
n=47
old=[(p,tuple(sorted(((p-i)%n,(p+4*i+1)%n)))) for p in (0,1) for i in range(1,9)]
oldi={x:i for i,x in enumerate(old)}
four=[sum(1<<j for j in c) for c in it.combinations(range(8),4)]
jobs=[x|(y<<8) for x in four for y in four];idx={K:j for j,K in enumerate(jobs)}
maps=[[oldi.get((p^flip,tuple(sorted(((a+s*u)%n,(a+s*v)%n)))),-1)
       for p,(u,v) in old] for flip,s,a in it.product((0,1),(1,-1),range(n))]
def imagejobs(K):
    inds=[i for i in range(16) if K>>i&1]
    return {idx[sum(1<<g[i] for i in inds)] for g in maps if all(g[i]>=0 for i in inds)}
def verify(K):
    pages=[[e for i,(q,e) in enumerate(old) if K>>i&1 and p==q] for p in (0,1)]
    for x in out[1:out[0]+1]:
        p,u=divmod(x//47,47);pages[p].append((u,x%47))
    A=[(1<<((u-1)%47))|(1<<((u+1)%47)) for u in range(47)]
    for Q in pages:
        assert all(not(a<c<b<d or c<a<d<b) for (a,b),(c,d) in it.combinations(Q,2))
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
        if not k:return 1
        if z.bit_count()<k:return 0
        h=z&-z
        return number(z^h,k)+number((z^h)&~A[h.bit_length()-1],k-1)
    alpha=next(k for k in range(23,0,-1) if number((1<<47)-1,k))
    assert alpha<19 and og>=7
    return pages,og,alpha
rng=random.Random(47977);cnt=Counter();candidate=None
for until,ms in ((110,185),(195,450),(270,1250)):
    seq=list(range(4900));rng.shuffle(seq);tried=set()
    for j in seq:
        if candidate or monotonic()>=start+until:break
        if j in tried or covered>>j&1:continue
        K=jobs[j];orbit=imagejobs(K);tried.update(orbit)
        r=lib.run(K,ms,stats,out)
        cnt["dfs nodes"]+=stats[0];cnt["pair-closure refutations"]+=stats[3]
        if r==0:
            cnt["excluded"]+=1
            for i in orbit:covered|=1<<i
        elif r==1:candidate=verify(K)
        else:cnt["timeout"]+=1
    print("seconds",round(monotonic()-start,1),"covered",covered.bit_count(),"/4900",dict(cnt),flush=True)
    if candidate or covered.bit_count()==4900:break
missing=[j for j in range(4900) if not covered>>j&1]
print("FINAL candidate",candidate,"excluded",covered.bit_count(),"remaining",len(missing),flush=True)
if missing:
    j=missing[0]
    print("First unresolved retained chord indices i, pages 0 then 1:",
          [[i+1 for i in range(8) if jobs[j]>>(8*p+i)&1] for p in (0,1)])
print("LEX4x4 covered b85:",base64.b85encode(covered.to_bytes(613,"little")).decode(),flush=True)
tmp.cleanup()
```
