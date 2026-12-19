```python
import base64, ctypes as C, itertools as it, os, random, subprocess, tempfile
from collections import Counter
from time import monotonic
from pysat.solvers import Solver, NoSuchSolverError
start=monotonic()
prior="""00aPl13)jp6;Mf*XI=mQzfbD5-(LIPyT^jsyn4z$Yxa8p1X(lyz^kPZfy;i|;QN37<+!f<|91XA=M#I#>;GSO{^!6P%l9$=e*Z2Y!#kh+^1p6J{_(cH|9ktpqg!nIO!oKgFQSD#Wa|IFZ<M&>zpd{1<NE>xuww&zuJ|4Ra){B+{c839Y=8Uz``vr*zxU0*{@&dGeFyH5;IH0(`~IW<`Ty^Kz4Lv~|NpJ;zu*6S^WXp0{r|1^<Go|$x4D1(_nH4@zssNR|1aj2>o&OT+v}R~zx4n9*AM-4{NMlozxQ7MnO|<|=fB_oZ{FYcyQ=yBzm5N2S1tbSfB&QI;eWgT{`%i&KDM$X*Z*o$?wx-#_}^bW!1>`T5B~4xyF_LfLx8N55dr|!#I_BzH!X9X?f>65+yDQa?f?I=|NQ>{&*m}zIeYx)UXy?SuipOuuW`S>@A>`PzW@8%f8G1<di*}+-tYguTx0h9xx4<~yT1Sab>uF+{=4u0Plsp!|JU#DfBEO{|Gj^`oA1AS|L<R4cPj6H?%VJG`~Uy{U#|E2Kd-;;`-b;>|Nn3Q|M$QD-|w!@{{L6w?_BRXZ~y<z+U|eb{{R1P0nW%r5B@Zn4k-TZ|Ml(v^=9UO`+M`>o`oNo-*^A+JO4Yx|JVN?_y6{lxbOeJUDtp2XZAn)|MBbp&dKoq@4sex|6g@~-~WF<|6RBF|GoduzS}rSax?9|sP8}LiDj?dM&9S|GN4=f-GO(#a0+<;{%?oYH8BO`tM46n|C^%#V88?n4B!9&00"""
covered=int.from_bytes(base64.b85decode(prior),"little")
assert covered.bit_count()==3387
src=r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <unordered_set>
#include <vector>
using W=uint64_t;
constexpr int N=47,B=19,M=940;
constexpr W ALL=(1ULL<<N)-1,ALT=0x5555555555555555ULL;
inline W bit(int v){return 1ULL<<v;}
inline int pc(W z){return __builtin_popcountll(z);}
inline int lo(W z){return __builtin_ctzll(z);}
inline int cap(W z){return pc(z&((z+(z&~(z<<1)&ALT))^ALT));}
inline W join(const W*a,W z){W q=0;while(z){q|=a[lo(z)];z&=z-1;}return q;}
inline void add(W*a,int u,int v){a[u]|=bit(v);a[v]|=bit(u);}
inline void del(W*a,int u,int v){a[u]&=~bit(v);a[v]&=~bit(u);}
struct St {W h[N],p[2][N];};
static St base,root,model;
static W nx[M][N],U[N],D[4][N],seed[N];
static int id[N][N],ends[M][2],old[16],page[M],active[M],na;
static uint8_t crossing[M][M],in[M],mand[M];
static std::vector<int> given;
static W state=56473238476013ULL;
static W rnd(){state^=state<<13;state^=state>>7;return state^=state<<17;}
static bool cross(int a,int b,int c,int d){return (a<c&&c<b&&b<d)||(c<a&&a<d&&d<b);}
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
static void take(St&s,int l){
    int j=l%M,p=l/M,u=ends[j][0],v=ends[j][1];
    add(s.h,u,v);del(s.p[0],u,v);del(s.p[1],u,v);
    for(int w=0;w<N;w++)s.p[p][w]&=nx[j][w];
}
static void filter(St&s){
    W two[N];
    for(int i=0;i<N;i++)two[i]=join(s.h,s.h[i]);
    for(int i=0;i<N;i++){
        W good=~join(two,two[i]);
        s.p[0][i]&=good;s.p[1][i]&=good;
    }
}
extern "C" void init(){
    memset(id,-1,sizeof(id));int m=0;
    for(int u=0;u<N;u++){
        add(base.h,u,(u+1)%N);
        for(int c=0;c<N;c++)if((c-B*u%N+N)%N<B)seed[c]|=bit(u);
        for(int v=u+1;v<N;v++){
            int d=std::min(v-u,N-v+u);if(d==1||d==2||d==4)continue;
            int j=m++;id[u][v]=id[v][u]=j;ends[j][0]=u;ends[j][1]=v;
            add(base.p[0],u,v);add(base.p[1],u,v);
            for(int w=0;w<N;w++){
                W z=ALL;for(int x=0;x<N;x++)if(cross(u,v,std::min(w,x),std::max(w,x)))z&=~bit(x);
                nx[j][w]=z;
            }
        }
    }
    assert(m==M);
    for(int j=0;j<M;j++)for(int h=0;h<M;h++)
        crossing[j][h]=cross(ends[j][0],ends[j][1],ends[h][0],ends[h][1]);
    for(int p=0;p<2;p++)for(int i=1;i<=8;i++)
        old[8*p+i-1]=p*M+id[(p+N-i)%N][(p+4*i+1)%N];
    for(int i=0;i<10000;i++){
        W z=rnd()&ALL,q=z;int k=0;
        while(q){W h=q&-q;q&=~(h|(h<<1));++k;}assert(cap(z)==k);
    }
}
extern "C" void job(int mask,int*pages){
    root=base;na=0;memset(in,0,M);memset(mand,0,M);
    for(int i=0;i<16;i++)if(mask&(1<<i)){take(root,old[i]);mand[old[i]%M]=1;}
    filter(root);
    for(int u=0;u<N;u++){
        U[u]=root.p[0][u]|root.p[1][u];
        D[0][u]=bit(u);D[1][u]=root.h[u];
        D[2][u]=join(root.h,root.h[u]);D[3][u]=join(root.h,D[2][u]);
    }
    for(int j=0;j<M;j++){
        int u=ends[j][0],v=ends[j][1];
        pages[j]=page[j]=((root.p[0][u]>>v)&1)+2*((root.p[1][u]>>v)&1);
    }
}
static int plit(int j,int p){return page[j]==3?(1+p)*M+j+1:j+1;}
extern "C" int activate(int j,int*out){
    if(in[j])return 0;
    assert(page[j]);int len=0,u=ends[j][0],v=ends[j][1];
    for(int i=0;i<na;i++){
        int h=active[i],x=ends[h][0],y=ends[h][1];bool bad=false;
        for(int d=0;d<=3&&!bad;d++)
            bad=((D[d][u]&bit(x))&&(D[3-d][v]&bit(y)))||
                ((D[d][u]&bit(y))&&(D[3-d][v]&bit(x)));
        if(bad){out[len++]=j+1;out[len++]=h+1;}
        else if(crossing[j][h])for(int p=0;p<2;p++)if(page[j]&page[h]&(1<<p)){
            out[len++]=plit(j,p);out[len++]=plit(h,p);
        }
    }
    active[na++]=j;in[j]=1;return len;
}
extern "C" void setmodel(int* ls,int n){
    model=root;given.clear();
    for(int i=0;i<n;i++){take(model,ls[i]);given.push_back(ls[i]);}
    filter(model);
}
extern "C" int cut(W I,int*out){
    int len=0;for(W z=I;z;){
        int u=lo(z);z&=z-1;
        for(W y=U[u]&z;y;y&=y-1)out[len++]=id[u][lo(y)];
    }
    return len;
}
static int path[6],cylen;static int*cybuf;
static void cyc(int u,int k,W used){
    if((k==3||k==5)&&path[1]<u&&(model.h[u]&bit(path[0]))){
        int opt[5],len=0;
        for(int i=0;i<k;i++){
            int j=id[path[i]][path[(i+1)%k]];
            if(j>=0&&!mand[j])opt[len++]=j;
        }
        assert(len>=3);
        if(cylen+len+1<32000){cybuf[cylen++]=len;for(int i=0;i<len;i++)cybuf[cylen++]=opt[i];}
    }
    if(k==5)return;
    for(W z=model.h[u]&~used&~(bit(path[0]+1)-1);z;z&=z-1){
        int v=lo(z);path[k]=v;cyc(v,k+1,used|bit(v));
    }
}
extern "C" int cycles(int*out){
    cybuf=out;cylen=0;
    for(int u=0;u<N;u++){path[0]=u;cyc(u,1,bit(u));}
    return cylen;
}
static bool independent(const St&s,W I,bool upper){
    for(W z=I;z;){int u=lo(z);z&=z-1;
        W a=s.h[u];if(upper)a|=s.p[0][u]|s.p[1][u];
        if(a&z)return false;
    }return true;
}
extern "C" int core(int*out,W*Iout){
    W a[N];for(int i=0;i<N;i++)a[i]=model.h[i]|model.p[0][i]|model.p[1][i];
    W I=ind(a,ALL,B);if(!I)return -1;
    auto T=given;
    for(int i=(int)T.size()-1;i>=0;i--){
        St t=root;for(int j=0;j<(int)T.size();j++)if(i!=j)take(t,T[j]);
        filter(t);if(independent(t,I,true))T.erase(T.begin()+i);
    }
    std::copy(T.begin(),T.end(),out);*Iout=I;return T.size();
}
static std::vector<W> pool;
static W h[N],u[N],buckets[172][72];
static int counts[172],best,budget,shift,sgn;
static int vertex(int v){return (shift+sgn*v+N)%N;}
static W lift(W I){W j=0;while(I){j|=bit(vertex(lo(I)));I&=I-1;}return j;}
static void put(W I,int cost){
    if(cost<best)best=cost;
    if(cost<=best+5&&counts[cost]<72)buckets[cost][counts[cost]++]=I;
}
static void enumerate(W q,W free,W single,W I,int k,int cost){
    if(--budget<=0)return;
    while(q&&cap(q)>=k){
        if(cost+std::max(0,k-cap(q&free))+std::max(0,k-cap(q&single))>best+3)return;
        W vbit=q&-q;q-=vbit;int v=lo(vbit),s=cost+pc(u[v]&I);
        if(s>best+3)continue;
        if(k==1){
            if(counts[s]<72)put(lift(I|vbit),s);
        }else enumerate(q&~h[v],free&~u[v],single&(~u[v]|free),I|vbit,k-1,s);
        if(budget<=0)return;
    }
}
extern "C" int separate(W*out,int work){
    W first=ind(model.h,ALL,B);if(!first)return 0;
    shift=rnd()%N;sgn=(rnd()&1)?1:-1;
    for(int i=0;i<N;i++){
        h[i]=u[i]=0;for(int j=0;j<N;j++){
            if(model.h[vertex(i)]&bit(vertex(j)))h[i]|=bit(j);
            if(U[vertex(i)]&bit(vertex(j)))u[i]|=bit(j);
        }
    }
    best=172;memset(counts,0,sizeof(counts));
    auto test=[](W I){
        int s=0;for(W z=I;z;){
            int v=lo(z);z&=z-1;
            if(model.h[v]&z)return;
            s+=pc(U[v]&z);if(s>best+5)return;
        }put(I,s);
    };
    test(first);for(W x:seed)test(x);
    int size=pool.size();
    if(size)for(int i=0;i<2400;i++)test(pool[rnd()%size]);
    budget=work;enumerate(ALL,ALL,ALL,0,B,0);
    int len=0;
    for(int s=best;s<=std::min(171,best+4);s++){
        for(int j=0;j<counts[s];j++){
            W x=buckets[s][j];out[len++]=x;
            if(j<5){if(pool.size()<32000)pool.push_back(x);else pool[rnd()%32000]=x;}
        }
    }
    assert(len);return len;
}
'''
tmp=tempfile.TemporaryDirectory()
cpp=os.path.join(tmp.name,"sep.cpp"); so=os.path.join(tmp.name,"sep.so")
with open(cpp,"w") as f:f.write(src)
subprocess.run(["c++","-std=c++17","-O3","-march=native","-shared","-fPIC",cpp,"-o",so],check=True)
lib=C.CDLL(so);lib.init()
Int=C.c_int; W=C.c_uint64
Pint=C.POINTER(Int); Pw=C.POINTER(W)
for name,args in dict(job=[Int,Pint],activate=[Int,Pint],setmodel=[Pint,Int],cut=[W,Pint],
                      cycles=[Pint],core=[Pint,Pw],separate=[Pw,Int]).items():
    getattr(lib,name).argtypes=args
pages=(Int*940)(); pairbuf=(Int*4000)(); cbuf=(Int*171)(); cycbuf=(Int*32000)()
masks=(W*400)(); ls=(Int*200)(); cs=(Int*200)(); witness=W()
M=940;n=47
old=[(p,tuple(sorted(((p-i)%n,(p+4*i+1)%n)))) for p in (0,1) for i in range(1,9)]
oldi={x:i for i,x in enumerate(old)}
four=[sum(1<<j for j in c) for c in it.combinations(range(8),4)]
jobs=[x|(y<<8) for x in four for y in four]; idx={K:j for j,K in enumerate(jobs)}
maps=[[oldi.get((p^flip,tuple(sorted(((a+s*u)%n,(a+s*v)%n)))),-1)
       for p,(u,v) in old] for flip,s,a in it.product((0,1),(1,-1),range(n))]
def imagejobs(K):
    inds=[i for i in range(16) if K>>i&1]
    return {idx[sum(1<<g[i] for i in inds)] for g in maps if all(g[i]>=0 for i in inds)}
ch=[(u,v) for u,v in it.combinations(range(n),2) if min(v-u,n-v+u) not in (1,2,4)]
seed=[sum(1<<j for j in range(n) if (c-19*j)%n<19) for c in range(n)]
cnt=Counter(); candidate=None
try: Solver(name="cadical195").delete();name="cadical195"
except NoSuchSolverError:name="g4"
def solve(K,deadline):
    global candidate
    lib.job(K,pages)
    active=set();seen=set()
    with Solver(name=name) as sol:
        add=sol.add_clause
        def load(I):
            if I in seen:return
            seen.add(I)
            cl=cbuf[:lib.cut(I,cbuf)]
            for j in cl:
                if j in active:continue
                active.add(j)
                if pages[j]==3:
                    e,p,q=j+1,M+j+1,2*M+j+1
                    for a in ((-e,p,q),(-p,e),(-q,e),(-p,-q)):add(a)
                z=pairbuf[:lib.activate(j,pairbuf)]
                for a,b in zip(z[::2],z[1::2]):add([-a,-b])
            add([j+1 for j in cl])
        for I in seed:load(I)
        lib.setmodel(ls,0)
        for I in masks[:lib.separate(masks,125000)]:load(I)
        while monotonic()<deadline:
            sol.conf_budget(1800)
            res=sol.solve_limited()
            if res is None:continue
            if not res:return True
            pos={x for x in sol.get_model() if x>0}
            L=[(pages[j]==2 or (pages[j]==3 and 2*M+j+1 in pos))*M+j for j in active if j+1 in pos]
            ls[:len(L)]=L;lib.setmodel(ls,len(L))
            data=cycbuf[:lib.cycles(cycbuf)];at=0
            while at<len(data):
                ln=data[at];at+=1
                add([-j-1 for j in data[at:at+ln]]);at+=ln
            cnt["models"]+=1
            r=lib.core(cs,C.byref(witness))
            if r>=0:
                add([-((l//M+1)*M+l%M+1 if pages[l%M]==3 else l%M+1) for l in cs[:r]])
                load(witness.value);cnt["geometric cores"]+=1
            found=masks[:lib.separate(masks,45000)]
            if found:
                for I in found:load(I)
            elif not data:
                P=[[e for i,(q,e) in enumerate(old) if K>>i&1 and p==q]+[ch[l%M] for l in L if l//M==p] for p in (0,1)]
                A=[1<<((u+1)%n)|1<<((u-1)%n) for u in range(n)]
                for Q in P:
                    assert not any(a<c<b<d or c<a<d<b for (a,b),(c,d) in it.combinations(Q,2))
                    for u,v in Q:A[u]|=1<<v;A[v]|=1<<u
                def step(z):
                    y=0
                    while z:
                        h=z&-z;y|=A[h.bit_length()-1];z-=h
                    return y
                og=n
                for u in range(n):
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
                alpha=next(k for k in range(23,0,-1) if number((1<<n)-1,k))
                assert og>=7 and alpha<=18
                candidate=(P,og,alpha)
                return False
    return False
rng=random.Random(47966)
for budget,until in ((.42,100),(1.2,202),(2.2,268)):
    seq=list(range(4900));rng.shuffle(seq)
    tried=set()
    for j in seq:
        if candidate or monotonic()>start+until:break
        if j in tried or covered>>j&1:continue
        orbit=imagejobs(jobs[j]);tried.update(orbit)
        if solve(jobs[j],min(start+until,monotonic()+budget)):
            for h in orbit:covered|=1<<h
            cnt["refuted"]+=1
        else:cnt["unfinished or found"]+=1
    print("seconds",round(monotonic()-start,1),"covered",covered.bit_count(),"/4900",dict(cnt),flush=True)
    if candidate or covered.bit_count()==4900:break
print("FINAL candidate",candidate,"cumulative coverage",covered.bit_count(),flush=True)
print("LEX4x4 covered b85:",base64.b85encode(covered.to_bytes(613,"little")).decode(),flush=True)
tmp.cleanup()
```
