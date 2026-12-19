```python
from itertools import combinations
from functools import lru_cache
from random import Random
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
import ctypes as C
import subprocess
from pysat.solvers import Cadical195

src = r'''
#include <algorithm>
#include <cstdint>
#include <random>
#include <set>
#include <vector>
using namespace std;
using B=uint32_t;
using M=__uint128_t;
static int n,k,p,w;
static const int U[]={0,1,4,8,11,15,19,23,27,31};
static B full,farred[32],adj[32];
static M allv,L[80],A[80],e[32][32];
static mt19937 rng(208331);
static inline M bit(int j){return M(1)<<j;}
static inline int pc(B x){return __builtin_popcount(x);}
static inline int mc(M x){return __builtin_popcountll(uint64_t(x))+__builtin_popcountll(uint64_t(x>>64));}
extern "C" void init(int P){
    n=29;k=9;p=P;w=10;full=(B(1)<<n)-1;allv=bit(p*w)-1;
    for(int i=0;i<n;++i){
        farred[i]=0;
        for(int j=0;j<n;++j){
            int d=abs(i-j);
            e[i][j]=(d && d<=w)?bit(min(i,j)%p*w+d-1):0;
            if(d>w)farred[i]|=B(1)<<j;
        }
    }
    for(int r=0;r<p;++r)for(int s=1;s<=w;++s){
        int q=r*w+s-1;L[q]=A[q]=0;
        for(int h=1;h<s;++h)L[q]|=bit(r*w+h-1);
        for(int h=s+1;h<=w;++h)A[q]|=bit(((r+s-h+2*p)%p)*w+h-1);
    }
}
static set<M> seeds;
static void gen(int i,int t,B S,M m){
    if(mc(m)>9)return;
    if(!t){seeds.insert(m);return;}
    for(int j=i;j<=n-t;++j){
        M h=m;
        for(B x=S;x;x&=x-1)h|=e[__builtin_ctz(x)][j];
        gen(j+1,t-1,S|(B(1)<<j),h);
    }
}
extern "C" int shortcuts(uint64_t *lo,uint64_t *hi,int cap){
    seeds.clear();gen(0,k,0,0);
    vector<M> v(seeds.begin(),seeds.end());
    sort(v.begin(),v.end(),[](M a,M b){return mc(a)==mc(b)?a<b:mc(a)<mc(b);});
    int t=min(cap,int(v.size()));
    for(int i=0;i<t;++i){lo[i]=uint64_t(v[i]);hi[i]=uint64_t(v[i]>>64);}
    return t;
}
static M implied(M blue){
    M red=0;
    for(int q=0;q<p*w;++q){
        bool l=bool(blue&L[q]),a=bool(blue&A[q]);
        if(l && a)red|=bit(q);
        if(blue&bit(q)){if(l)red|=A[q];if(a)red|=L[q];}
    }
    return red;
}
// common contains ALL common definitely-red neighbours of chosen vertices,
// including earlier skipped vertices. choices imposes a search order only.
static bool force(B choices,B common,int t){
    if(pc(common)>=U[t])return true;
    if(t==8 && pc(common)>=25){
        B I=(B(1)<<25)-1;
        for(int j=0;j<=4;++j,I<<=1)if((common&I)==I)return true;
    }
    while(pc(choices)>=t){
        B b=choices&-choices;choices^=b;
        B h=common&adj[__builtin_ctz(b)];
        if(force(choices&h,h,t-1))return true;
    }
    return false;
}
static bool ruled(M red){
    for(int i=0;i<n;++i){
        B b=farred[i];
        for(int j=max(i-w,0);j<=min(n-1,i+w);++j)
            if(e[i][j]&red)b|=B(1)<<j;
        adj[i]=b;
    }
    return force(full,full,k);
}
extern "C" int cut(uint64_t lo,uint64_t hi,int mode,int *out){
    M blue=M(lo)|(M(hi)<<64),red=mode==1?0:allv^blue;
    if(!mode)blue=0;
    M imp=implied(blue);
    if(!ruled(red|imp))return -1;
    vector<int> ls;
    for(int q=0;q<p*w;++q){
        if(red&bit(q))ls.push_back(q+1);
        if(blue&bit(q))ls.push_back(-q-1);
    }
    shuffle(ls.begin(),ls.end(),rng);
    if(mode==2 && (rng()&1))
        stable_partition(ls.begin(),ls.end(),[](int a){return a>0;});
    int m=0;
    for(int a:ls){
        M b=bit(abs(a)-1);
        if(a>0){
            if(ruled((red^b)|imp))red^=b;else out[m++]=a;
        }else{
            M h=implied(blue^b);
            if(ruled(red|h)){blue^=b;imp=h;}else out[m++]=a;
        }
    }
    return m;
}
'''

with TemporaryDirectory() as td:
    path=Path(td)
    (path/'o.cpp').write_text(src)
    subprocess.run(['c++','-std=c++17','-O3','-fPIC','-shared',
                    str(path/'o.cpp'),'-o',str(path/'o.so')],check=True)
    lib=C.CDLL(str(path/'o.so'))
    u64=C.c_uint64
    lib.init.argtypes=[C.c_int]
    lib.cut.argtypes=[u64,u64,C.c_int,C.POINTER(C.c_int)]
    lib.shortcuts.argtypes=[C.POINTER(u64),C.POINTER(u64),C.c_int]
    out=(C.c_int*80)()
    cap=24000
    low=(u64*cap)()
    high=(u64*cap)()

    def run(p,deadline):
        n,k,w=29,9,10
        start=monotonic()
        rng=Random(513+p)
        def var(i,j):return (i%p)*w+j-i
        def vs(S):
            return tuple(sorted({var(i,j) for i,j in combinations(sorted(S),2)
                                 if j-i<=w}))
        aps={tuple(sorted((-var(a,d),-var(b,d),-var(b,c))))
             for a,b,c,d in combinations(range(n),4) if d-a<=w}
        lib.init(p)
        with Cadical195(bootstrap_with=sorted(aps)) as sat:
            T=p*w+1
            top=T
            sat.add_clause([T])
            @lru_cache(None)
            def either(a,b):
                nonlocal top
                if a==-T or a==b:return b
                if b==-T:return a
                if a==T or b==T or a==-b:return T
                top+=1
                sat.add_clause([-a,top]);sat.add_clause([-b,top])
                sat.add_clause([a,b,-top])
                return top
            def both(a,b):return -either(-a,-b)

            # It suffices to search inclusion-maximal AP4-free masks:
            # adding blue cannot create an independent k-set. For each
            # red variable, toggling it must complete an AP4 as the outer,
            # middle, or inner edge. n >= p+w realizes every translate type.
            L={};A={};inner={};outer={}
            for r in range(p):
                x=y=-T
                for s in range(1,w+1):
                    q=r*w+s;L[q]=x;x=either(x,q)
                    h=w+1-s;q=((r-h)%p)*w+h;A[q]=y;y=either(y,q)
            for r in range(p):
                x=y=-T
                for s in range(1,w+1):
                    h=w+1-s;q=r*w+h
                    inner[q]=x;x=either(x,both(q,A[q]))
                    q=((r-s)%p)*w+s
                    outer[q]=y;y=either(y,both(q,L[q]))
            for q in range(1,p*w+1):
                sat.add_clause([-q,-L[q],-A[q]])
                for h in (L[q],A[q]):
                    sat.add_clause([q,inner[q],outer[q],h])

            # U[8]=27 gives min degree 29-27=2; count neighbours,
            # not distinct mask variables, when two positions coincide.
            for i in range(n):
                inc=[var(min(i,j),max(i,j)) for j in range(n) if 0<abs(i-j)<=w]
                for h in range(len(inc)):
                    sat.add_clause(inc[:h]+inc[h+1:])

            # Turn 3 proved both periods UNSAT at (25,8), for arbitrary
            # initial phase. Thus no vertex can be red to an entire
            # consecutive 25-vertex interval disjoint from it.
            for j in range(n-25+1):
                I=range(j,j+25)
                for i in range(n):
                    if i not in I:
                        sat.add_clause(sorted({var(min(i,h),max(i,h))
                                               for h in I if abs(i-h)<=w}))
            seen=set()
            def add(c):
                c=tuple(sorted(c))
                if c not in seen:
                    seen.add(c);sat.add_clause(c)
            def bits(b):
                while b:
                    t=b&-b;b^=t
                    yield t.bit_length()
            sm=set()
            for h in range(lib.shortcuts(low,high,cap)):
                m=low[h]|(high[h]<<64)
                sub=(m-1)&m
                while sub and sub not in sm:sub=(sub-1)&m
                if not sub:
                    sm.add(m);add(bits(m))
            for rr in combinations(range(p),3):
                V=[i for i in range(n) if i%p in rr]
                for cl in {vs(S) for S in combinations(V,k)}:add(cl)
            def learn(b,mode):
                m=lib.cut(b&((1<<64)-1),b>>64,mode,out)
                if m>=0:add(out[:m])
            for _ in range(420):
                b=sum(1<<j for j in rng.sample(range(p*w),rng.randrange(4,2*p+1)))
                learn(b,0)

            def maximum(rows):
                states={0:0}
                for j in range(n):
                    inc=sum(1<<(s-1) for s in range(1,min(w,j)+1)
                            if rows[(j-s)%p]>>(s-1)&1)
                    nxt={}
                    for H,V in states.items():
                        h=H*2&1023
                        if h not in nxt or V.bit_count()>nxt[h].bit_count():
                            nxt[h]=V
                        if not H&inc:
                            v=V|1<<j
                            if h+1 not in nxt or v.bit_count()>nxt[h+1].bit_count():
                                nxt[h+1]=v
                    states=nxt
                return max(states.values(),key=int.bit_count)

            models=0;best=n+1;rows0=None;status='TIME LIMIT'
            print("start",(n,k,p),"initial cuts",len(seen),"short minimal",len(sm),
                  "prep seconds",round(monotonic()-start,1),flush=True)
            while monotonic()<deadline:
                sat.conf_budget(1800)
                ok=sat.solve_limited()
                if ok is None:continue
                if not ok:status='UNSAT';break
                models+=1
                b=sum(1<<(q-1) for q in sat.get_model() if 1<=q<=p*w)
                rows=[(b>>(w*r))&1023 for r in range(p)]
                m=maximum(rows)
                S=[i for i in range(n) if m>>i&1]
                if len(S)<best:best=len(S);rows0=rows
                if best<k:status='COUNTEREXAMPLE';break
                add(vs(S[:k]))
                for _ in range(30):
                    J=sorted(rng.sample(S,k))
                    for shift in range(-J[0],min(p-J[0],n-J[-1])):
                        add(vs(i+shift for i in J))
                for mode in [0,1,2]*10:learn(b,mode)
            print((n,k,p),status,"models",models,"cuts",len(seen),
                  "seconds",round(monotonic()-start,1),flush=True)
            if rows0 is not None:
                def blue(i,j):
                    return 0<j-i<=w and (rows0[i%p]>>(j-i-1))&1
                ap4=sum(blue(a,d) and blue(b,d) and blue(b,c)
                        for a,b,c,d in combinations(range(n),4))
                adj=[sum(1<<j for j in range(n) if blue(min(i,j),max(i,j)))
                     for i in range(n)]
                @lru_cache(None)
                def exact(V):
                    if not V:return 0
                    t=V&-V;R=V^t
                    return max(exact(R),1+exact(R&~adj[t.bit_length()-1]))
                alpha=exact((1<<n)-1)
                assert (ap4,alpha)==(0,best)
                print("verified AP4",ap4,"alpha",alpha,"rows",rows0,flush=True)
            either.cache_clear()

    start=monotonic()
    run(7,start+135)
    run(8,start+281)
```
