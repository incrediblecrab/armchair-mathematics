```python
import ctypes
import os
import shutil
import subprocess
import tempfile
from collections import Counter
from itertools import combinations
from time import monotonic

import numpy as np

src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <vector>
#include <chrono>
using namespace std;
using M=uint32_t;
using I=int64_t;
struct Item {M x; int w;};
struct Timed {};
struct Solve {
    M T, ts[3];
    I best=0,nodes=0;
    vector<M> ans;
    chrono::steady_clock::time_point end;
    static int pop(M x){return __builtin_popcount(x);}
    Solve(M t,double seconds):T(t){
        for(int j=0;j<3;j++){ts[j]=t&-t;t^=ts[j];}
        end=chrono::steady_clock::now()+chrono::milliseconds((int)(seconds*1000));
    }
    void seed(const vector<Item>& v,M bit){
        I wt=0;
        for(auto p:v) if(bit ? (p.x&bit)!=0 : pop(p.x&T)>=2) wt+=p.w;
        if(wt<=best)return;
        best=wt; ans.clear();
        for(auto p:v) if(bit ? (p.x&bit)!=0 : pop(p.x&T)>=2) ans.push_back(p.x);
    }
    // A donor contains s. An extra does not. Disjoint donor/extra masks
    // force an omission; no donor or extra may pay beyond its weight.
    bool star_bound(const vector<Item>& v,M s,I total,I star){
        I need=total-best;
        if(!need)return true;
        if(star<need || total-star<need)return false;
        constexpr int K=256;
        M donor[K];int rem[K],k=0;
        for(auto p:v)if(p.x&s){
            donor[k]=p.x;rem[k]=p.w;if(++k==K)break;
        }
        // Keep donors in decreasing initial weight order; compress when spent.
        for(auto p:v)if(!(p.x&s)){
            int left=p.w;
            for(int j=0;j<k && left;j++)if(!(p.x&donor[j])){
                int take=min(left,rem[j]);need-=take;
                if(need<=0)return true;
                left-=take;rem[j]-=take;
                if(!rem[j]){
                    for(int h=j+1;h<k;h++){donor[h-1]=donor[h];rem[h-1]=rem[h];}
                    --k;--j;
                }
            }
            if(!k)break;
        }
        return false;
    }
    I small_bound(const vector<Item>& v,I total){
        // Pack mutually disjoint pairs/triples in the heaviest prefix only.
        constexpr int K=120;
        int n=min((int)v.size(),K),r[K];
        for(int i=0;i<n;i++)r[i]=v[i].w;
        for(int i=0;i<n;i++)if(r[i]){
            for(int j=i+1;j<n && r[i];j++)if(r[j] && !(v[i].x&v[j].x)){
                M z=v[i].x|v[j].x;
                for(int h=j+1;h<n && r[i] && r[j];h++)if(r[h] && !(v[h].x&z)){
                    int a=min(r[i],min(r[j],r[h]));
                    r[i]-=a;r[j]-=a;r[h]-=a;total-=2*(I)a;
                }
                int a=min(r[i],r[j]);r[i]-=a;r[j]-=a;total-=a;
                if(total<=best)return total;
            }
        }
        return total;
    }
    void visit(const vector<Item>& v,I total){
        if(total<=best)return;
        if((++nodes&31)==1 && chrono::steady_clock::now()>=end)throw Timed{};
        I st[3]={}; for(auto p:v)for(int j=0;j<3;j++)if(p.x&ts[j])st[j]+=p.w;
        int order[3]={0,1,2};
        sort(order,order+3,[&](int a,int b){return st[a]>st[b];});
        if(st[order[0]]>best)seed(v,ts[order[0]]);
        if(total<=best || small_bound(v,total)<=best)return;
        if(star_bound(v,ts[order[0]],total,st[order[0]]))return;
        // A cut Q with |Q & T|=1 branches only on singleton-trace masks:
        // if a selected mask lies inside Q, no selected mask is disjoint
        // from Q. Otherwise all masks inside Q may be discarded.
        constexpr int K=96;
        int n=min((int)v.size(),K);
        M cut=0;I score=0;
        auto rate=[&](M q){
            I l=0,r=0;
            for(int i=0;i<n;i++){auto p=v[i];if(!(p.x&~q))l+=p.w;
                else if(!(p.x&q))r+=p.w;}
            I a=4*min(l,r)+max(l,r)/8;
            if(l && r && a>score){cut=q;score=a;}
        };
        for(int i=0;i<n;i++)if(pop(v[i].x&T)==1)rate(v[i].x);
        // Group external witnesses by their incidence with the three heavy
        // singleton classes. These virtual cuts are only branch heuristics.
        I freq[3][31]={};
        for(int i=0;i<n;i++){
            M s=v[i].x&T;
            if(pop(s)!=1)continue;
            int j=s==ts[0]?0:s==ts[1]?1:2;
            for(M x=v[i].x&~T;x;x&=x-1)freq[j][__builtin_ctz(x)]+=v[i].w;
        }
        for(int j=0;j<3;j++)for(int k:{1,2,4,8}){
            M q=ts[j];
            for(int h=0;h<31;h++)if(!(T&(1u<<h)) &&
                k*freq[j][h]>freq[(j+1)%3][h]+freq[(j+2)%3][h])q|=1u<<h;
            rate(q);
        }
        if(!cut){
            // Exact independence test and fallback pivot, including the tail.
            for(auto p:v)if(pop(p.x&T)==1){
                bool conflict=false;
                for(auto q:v)if(!(p.x&q.x)){conflict=true;break;}
                if(conflict){cut=p.x;break;}
            }
        }
        if(!cut){
            best=total;ans.clear();for(auto p:v)ans.push_back(p.x);return;
        }
        vector<Item> no,yes;no.reserve(v.size());yes.reserve(v.size());
        I l=0,r=0;
        for(auto p:v){
            if(p.x&~cut)no.push_back(p);else l+=p.w;
            if(p.x&cut)yes.push_back(p);else r+=p.w;
        }
        assert(l && r);
        if(l<r){visit(no,total-l);visit(yes,total-r);}
        else {visit(yes,total-r);visit(no,total-l);}
    }
};
extern "C" int run(const M* m,const int* w,int n,M T,double budget,
                   I* result,M* chosen){
    Solve s(T,budget);vector<Item> v;I total=0;
    for(int i=0;i<n;i++){v.push_back({m[i],w[i]});total+=w[i];}
    sort(v.begin(),v.end(),[](auto p,auto q){
        return p.w!=q.w?p.w>q.w:p.x<q.x;
    });
    for(M bit:s.ts)s.seed(v,bit);
    s.seed(v,0);
    int status=1;
    try{s.visit(v,total);}catch(Timed&){status=0;}
    result[0]=s.best;result[1]=s.nodes;result[2]=s.ans.size();
    copy(s.ans.begin(),s.ans.end(),chosen);
    return status;
}
'''

n=31
U=(1<<31)-1
def rot(x,t):
    t%=31
    return ((x<<t)&U)|(x>>(31-t))
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b
def subs(x):
    y=x
    while True:
        yield y
        if not y:return
        y=(y-1)&x
def canon(x):
    return min(rot(x,-p) for p in bits(x))
def multiply(x,a):
    return sum(1<<(p*a%31) for p in bits(x))
tr=[(a,b,1|(1<<a)|(1<<b)) for a,b in combinations(range(1,31),2)
    if canon(1|(1<<a)|(1<<b))==1|(1<<a)|(1<<b)]
assert len(tr)==145
def reps(d):
    # Enumerate complements instead: every affine orbit has a member
    # containing 0 and 1, and all such members are obtained from ordered pairs.
    k=31-d
    seen=set()
    out=[]
    inv=[0]+[pow(i,-1,31) for i in range(1,31)]
    for tail in combinations(range(2,31),k-2):
        B=3|sum(1<<p for p in tail)
        if B in seen:continue
        pos=(0,1)+tail
        for i in pos:
            z=rot(B,-i)
            for j in pos:
                if i!=j:seen.add(multiply(z,inv[(j-i)%31]))
        D=U^B
        D=rot(D,-sum(bits(D))*pow(d,-1,31))
        out.append(min(multiply(D,a) for a in range(1,31)))
    from math import comb
    assert len(seen)==comb(29,k-2) and len(set(out))==len(out)
    return sorted(out)

def screen(D,d):
    from math import comb
    R=[rot(D,t) for t in range(31)]
    point=[rot(multiply(D,30),p) for p in range(31)]
    hp=Counter((D&r).bit_count() for r in R[1:])
    hc=Counter();pl=[0]*16;closed=[]
    for a,b,t in tr:
        h=D&R[a]&R[b];k=h.bit_count();hc[k]+=1
        m=U
        for p in bits(h):m&=point[p]
        if m==t:closed.append((a,b,t,k))
        for x in (a,b,b-a):
            f=min(x,31-x)
            if pl[f]<k:pl[f]=k
    up=sum(min(comb(d,j),sum(v*comb(k,j) for k,v in hp.items())//2,
               3*sum(v*comb(k,j) for k,v in hc.items())) for j in range(d+1))
    candidates=[(a,b,t,k) for a,b,t,k in closed
                if 3*up-sum(1<<pl[min(x,31-x)] for x in (a,b,b-a))+(1<<k)>1<<d]
    return point,len(closed),candidates

def local(D,point):
    w={U:1}
    for p in bits(D):
        v=point[p]
        nxt=w.copy()
        for x,c in w.items():
            y=x&v
            if y.bit_count()>=3:nxt[y]=nxt.get(y,0)+c
        w=nxt
    return w

def certify(D,T,sel,expected):
    R=[rot(D,t) for t in range(31)]
    wanted=set(sel); maxima={};counts=Counter();prior=[]
    for t in bits(T):
        for h in subs(R[t]):
            if any(not h&~r for r in prior):continue
            m=sum(1<<i for i,r in enumerate(R) if not h&~r)
            if m in wanted:
                counts[m]+=1;maxima[m]=maxima.get(m,0)|h
        prior.append(R[t])
    assert sum(counts.values())==expected>1<<D.bit_count() and counts.keys()==wanted
    for m,h in maxima.items():
        assert sum(1<<i for i,r in enumerate(R) if not h&~r)==m
        assert all(m&z for z in wanted)
    print("VERIFIED EXCESS: D,T,selected,count",D,T,sel,expected,flush=True)

with tempfile.TemporaryDirectory() as td:
    so=os.path.join(td,"solve.so")
    subprocess.run([shutil.which("c++"),"-O3","-march=native","-shared","-fPIC",
                    "-std=c++17","-x","c++","-","-o",so],input=src,text=True,check=True)
    lib=ctypes.CDLL(so)
    ptr=np.ctypeslib.ndpointer
    lib.run.argtypes=[ptr(np.uint32,1,"C" if False else None,flags="C_CONTIGUOUS"),
                      ptr(np.int32,1,flags="C_CONTIGUOUS"),ctypes.c_int,ctypes.c_uint32,
                      ctypes.c_double,ptr(np.int64,1,flags="C_CONTIGUOUS"),
                      ptr(np.uint32,1,flags="C_CONTIGUOUS")]
    def solve(W,T,budget):
        m=np.fromiter(W,dtype=np.uint32); w=np.fromiter(W.values(),dtype=np.int32)
        chosen=np.empty_like(m);result=np.zeros(3,dtype=np.int64)
        ok=lib.run(m,w,len(W),T,budget,result,chosen)
        best,nodes,length=map(int,result)
        sel=list(map(int,chosen[:length]))
        assert T in sel and sum(W[x] for x in sel)==best
        return ok,best,nodes,sel
    start=monotonic()
    for d in (24,25,26,27):
        ds=reps(d)
        stats=Counter();hard=[];peak=(0,0,0,0);rawpeak=(0,0,0)
        for D in ds:
            if monotonic()-start>257:break
            point,closed,cand=screen(D,d)
            if cand:
                E=local(D,point);A=sum(E.values())
                P=[sum(v for m,v in E.items() if m&(1<<i)) for i in range(16)]
                stab=[a for a in range(1,31) if multiply(D,a)==D]
                cache={}
                for a,b,T,k in cand:
                    raw=3*A-sum(P[min(x,31-x)] for x in (a,b,b-a))+(1<<k)
                    if raw<=1<<d:continue
                    stats["above"]+=1
                    rawpeak=max(rawpeak,(raw,D,T))
                    key=min(canon(multiply(T,u)) for u in stab)
                    if key not in cache:
                        W={rot(m,s):v for s in (0,a,b) for m,v in E.items()}
                        assert sum(W.values())==raw and T in W
                        if monotonic()-start<257:
                            ok,opt,nodes,sel=solve(W,T,1.5)
                            if opt>1<<d:certify(D,T,sel,opt);raise SystemExit
                        else:ok,opt,nodes=0,0,0
                        cache[key]=ok,opt
                        stats["distinct"]+=1;stats["nodes"]+=nodes
                        if not ok:hard.append((D,T,len(W),raw,opt))
                    ok,opt=cache[key]
                    if ok:
                        stats["certified"]+=1
                        peak=max(peak,(opt,raw,D,T))
            stats["closed"]+=closed;stats["D"]+=1
        print("d",d,"out_of",len(ds),dict(stats),"rawpeak",rawpeak,
              "max_exact_on_certified",peak,"hard_distinct",len(hard),
              "hard_examples",hard[:8],"time",round(monotonic()-start,1),flush=True)
        if stats["D"]!=len(ds):break
```
