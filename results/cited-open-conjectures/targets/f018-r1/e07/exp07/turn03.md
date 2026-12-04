```python
import os, shutil, subprocess, tempfile, time
from collections import defaultdict
from functools import cache
from fractions import Fraction
from math import comb, prod

S = ("03","36","06","02","35","68")
D = ("15","17","18","24","25","57")
G = (1,2,3,1,2,3)
U = tuple(256**i for i in reversed(range(6)))
bias = 128*sum(U)

def unpack(e):
    return tuple((e+bias)//u%256-128 for u in U)

def mul(f,g):
    h = defaultdict(int)
    for d,w in g.items():
        for e,v in f.items():
            h[e+d] += w*v
    return dict(h)

def factors(seed):
    chords = [tuple(map(int,s)) for s in seed]
    @cache
    def p(i,j):
        if j==i+1 or (i,j)==(0,8): return {0:1}
        if (i,j) in chords: return {U[chords.index((i,j))]:1}
        for t,(k,l) in enumerate(chords):
            if k<i<l<j or i<k<j<l:
                a,b,c,d = sorted((i,j,k,l))
                h = defaultdict(int)
                for f in (mul(p(a,b),p(c,d)),mul(p(a,d),p(b,c))):
                    for e,v in f.items(): h[e-U[t]] += v
                return dict(h)
        raise ValueError((i,j))
    return [p(*map(int,s)) for s in D]

def flip(f,i):
    P,d = {2:(U[1],U[0]+U[5]-U[1]),3:(0,U[0]),4:(0,U[1])}[i]
    layers = defaultdict(dict)
    for e,w in f.items(): layers[unpack(e)[i]][e] = w
    result = {}
    for k,H in layers.items():
        for _ in range(max(0,-k)):
            Q = {}
            for e in sorted(H):
                v = H[e]-Q.get(e-d,0)
                assert v>=0 and (not v or e+d in H)
                if v: Q[e] = v
            H = Q
        if k>0: H = mul(H,{j*d:comb(k,j) for j in range(k+1)})
        result.update((e+k*(P-2*U[i]),w) for e,w in H.items())
    return result

old = factors(S)
cases = []
for J in ((2,),(3,2),(3,4)):
    seed = tuple({2:"38",3:"13",4:"46"}[i] if i in J else s for i,s in enumerate(S))
    F = old
    for i in J: F = [flip(g,i) for g in F]
    assert F == factors(seed)
    cases.append(F)

source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using V=unsigned __int128;
using K=int64_t;
using Wide=array<uint64_t,8>;
string dec(V x){
    string s;
    do{s.push_back('0'+int(x%10)); x/=10;}while(x);
    reverse(s.begin(),s.end());return s;
}
int bits(V x){
    uint64_t h=x>>64;
    return h?128-__builtin_clzll(h):(x?64-__builtin_clzll(uint64_t(x)):0);
}
Wide product4(V a,V b,V c,V d){
    Wide w{};w[0]=uint64_t(a);w[1]=uint64_t(a>>64);
    int len=2;
    for(V f:{b,c,d}){
        Wide v{};uint64_t u[2]={uint64_t(f),uint64_t(f>>64)};
        for(int i=0;i<len;++i){
            V t=V(w[i])*u[0]+v[i];v[i]=uint64_t(t);
            t=V(w[i])*u[1]+v[i+1]+(t>>64);
            v[i+1]=uint64_t(t);v[i+2]=uint64_t(t>>64);
        }
        w=v;len+=2;
    }
    return w;
}
struct T{K k;int x,w;};
struct Row{K k;int l,h;size_t o;};
struct Poly{vector<Row> r;vector<V> a;};
struct Stat{uint64_t count=0,ceiling=0;K key=0;int x=0;V l=0,m=0,r=0;};
int inner;
K unit[6],bias;
int get(K k,int j){return int(((k+bias)/unit[j])%256)-128;}
void record(Stat& s,K key,int x,V l,V m,V r){
    ++s.count;
    if(s.count>1){
        if(!s.m)return;
        if(s.ceiling){
            int shift=max(0,bits(max({l,m,r}))-27);
            uint64_t L=l>>shift,M=m>>shift,R=r>>shift;
            if(shift){++L;++R;}
            if((V(M)*M<<20)>=V(L)*R*s.ceiling)return;
        }
        if(max({l,m,r,s.l,s.m,s.r})<=UINT32_MAX){
            if(m*m*s.l*s.r>=s.m*s.m*l*r)return;
        }else{
            Wide left=product4(m,m,s.l,s.r),right=product4(s.m,s.m,l,r);
            if(!lexicographical_compare(left.rbegin(),left.rend(),right.rbegin(),right.rend()))return;
        }
    }
    s.key=key;s.x=x;s.l=l;s.m=m;s.r=r;s.ceiling=0;
    int shift=max(0,bits(max({l,m,r}))-27);
    V L=l>>shift,R=r>>shift,M=(m>>shift)+(shift!=0);
    if(L && R){
        V d=L*R,cap=((M*M<<20)+d-1)/d;
        if(cap<(V(1)<<60))s.ceiling=uint64_t(cap);
    }
}
Poly multiply(const Poly& p,const vector<T>& g,int yl,int yh,bool split){
    Poly q;
    size_t nr=p.r.size(),ng=g.size(),at[24]={},out=0;
    assert(ng<=24);
    for(;;){
        K k=LLONG_MAX;
        for(size_t t=0;t<ng;++t) if(at[t]<nr)k=min(k,p.r[at[t]].k+g[t].k);
        if(k==LLONG_MAX)break;
        int l=INT_MAX,h=INT_MIN;
        for(size_t t=0;t<ng;++t){
            if(at[t]==nr)continue;
            const auto &r=p.r[at[t]];
            if(r.k+g[t].k==k){
                l=min(l,r.l+g[t].x);h=max(h,r.h+g[t].x);++at[t];
            }
        }
        if(split){int y=get(k,4);if(y<yl||y>yh)continue;}
        q.r.push_back({k,l,h,out});out+=h-l+1;
    }
    q.a.resize(out);
    for(const T& t:g){
        size_t j=0;
        for(const Row& r:p.r){
            K k=r.k+t.k;
            while(j<q.r.size() && q.r[j].k<k)++j;
            if(j==q.r.size())break;
            if(q.r[j].k!=k)continue;
            V* dest=q.a.data()+q.r[j].o+(r.l+t.x-q.r[j].l);
            const V* src=p.a.data()+r.o;
            if(t.w==1){for(int i=0;i<=r.h-r.l;++i)dest[i]+=src[i];}
            else{for(int i=0;i<=r.h-r.l;++i)dest[i]+=src[i]*t.w;}
        }
    }
    return q;
}
void scan(const Poly& p,int j,Stat& s,int yl,int yh){
    size_t m=0,r=0,n=p.r.size();K step=unit[j];
    for(const Row& a:p.r){
        int y=get(a.k,4);if(y<yl||y>yh)continue;
        while(r<n && p.r[r].k<a.k+2*step)++r;
        if(r==n)break;
        if(p.r[r].k!=a.k+2*step)continue;
        while(p.r[m].k<a.k+step)++m;
        const Row& b=p.r[m],&c=p.r[r];
        int dx=(inner==j),l=max(a.l,c.l-2*dx),h=min(a.h,c.h-2*dx);
        for(int x=l;x<=h;++x){
            V L=p.a[a.o+x-a.l],R=p.a[c.o+x+2*dx-c.l];
            if(!(L&&R))continue;
            V M=(b.k==a.k+step && x+dx>=b.l && x+dx<=b.h)?p.a[b.o+x+dx-b.l]:0;
            record(s,a.k+step,x+dx,L,M,R);
        }
    }
}
int main(){
    int ci;
    while(cin>>ci>>inner){
        K u=1;bias=0;
        for(int j=5;j>=0;--j)if(j!=inner){unit[j]=u;bias+=128*u;u*=256;}else unit[j]=0;
        vector<vector<T>> fs(6);
        array<int,6> lo,hi,nn;int total=0;
        for(int &n:nn){cin>>n;total+=n;}
        for(int t=0;t<6;++t){
            int s;cin>>s;lo[t]=999;hi[t]=-999;
            while(s--){
                int e[6],w;K k=0;
                for(int j=0;j<6;++j){cin>>e[j];k+=unit[j]*e[j];}
                cin>>w;fs[t].push_back({k,e[inner],w});
                lo[t]=min(lo[t],e[4]);hi[t]=max(hi[t],e[4]);
            }
        }
        int ly=0,hy=0;vector<int> seq;
        for(int t=0;t<6;++t){ly+=lo[t]*nn[t];hy+=hi[t]*nn[t];for(int i=0;i<nn[t];++i)seq.push_back(t);}
        bool split=total>=34;
        stable_sort(seq.begin(),seq.end(),[&](int a,int b){
            if(split && hi[a]-lo[a]!=hi[b]-lo[b])return hi[a]-lo[a]>hi[b]-lo[b];
            return fs[a].size()<fs[b].size();
        });
        int width=split?4:hy-ly+1;
        Stat stats[6];uint64_t terms=0;V mass=0;
        for(int y=ly;y<=hy;y+=width){
            int end=min(hy,y+width-1),rl=ly,rh=hy;
            Poly p;p.r.push_back({0,0,0,0});p.a.push_back(1);
            for(int t:seq){
                rl-=lo[t];rh-=hi[t];
                p=multiply(p,fs[t],y-rh,end+2-rl,split);
            }
            for(const Row& row:p.r)if(get(row.k,4)<=end)
                for(int x=row.l;x<=row.h;++x){V v=p.a[row.o+x-row.l];terms+=(v!=0);mass+=v;}
            for(int j=0;j<6;++j)scan(p,j,stats[j],y,end);
        }
        cout<<terms<<" "<<dec(mass)<<"\n";
        for(auto &s:stats){
            cout<<s.count<<" "<<dec(s.l)<<" "<<dec(s.m)<<" "<<dec(s.r);
            for(int i=0;i<6;++i)cout<<" "<<(i==inner?s.x:get(s.key,i));
            cout<<"\n";
        }
    }
}
'''

jobs = [(ci,tuple(m*n for n in G)) for m in (1,2,3) for ci in range(3)]
jobs += [(1,tuple(n+(k if i in extra else 0) for i,n in enumerate(G)))
         for k in (1,3,6,9) for extra in ((3,),(3,5),(1,2))]
jobs += [(2,(N,2*N+r,3*N,N+s,2*N+s,3*N+r))
         for N in (1,2,3) for r in range(3) for s in range(3) if r or s]
jobs = list(dict.fromkeys(jobs))

def data(ci,P):
    F=cases[ci]
    mass=prod(sum(f.values())**n for f,n in zip(F,P))
    assert mass<2**128
    for j in range(6):
        assert sum(n*max(abs(unpack(e)[j]) for e in f) for n,f in zip(P,F))<125
    return " ".join(map(str,[ci,(1 if ci==2 else 0),*P]+[
        z for f in F for z in [len(f),*(t for e,w in f.items() for t in (*unpack(e),w))]]))+"\n",mass

workspace=tempfile.mkdtemp(prefix="partialmark-")
exe=os.path.join(workspace,"scan")
cc=shutil.which("g++") or shutil.which("clang++")
assert cc
proc=subprocess.run([cc,"-std=c++17","-O3","-x","c++","-","-o",exe],
                    input=source,text=True,capture_output=True)
assert proc.returncode==0,proc.stderr[:5000]
jobfile=os.path.join(workspace,"jobs")
with open(jobfile,"w") as f:
    for ci,P in jobs: f.write(data(ci,P)[0])
print("workspace",workspace,"jobs",len(jobs),flush=True)
start=time.monotonic()
ref=[(8086,0,0,0,4056,0),(1526,0,0,0,772,0),(8809,12844,11596,5085,3473,4361)]
aggregate=[0,0,0]
for i,(ci,P) in enumerate(jobs):
    remaining=270-(time.monotonic()-start)
    if remaining<8:
        print("resume at zero-based index",i,flush=True)
        break
    text,mass=data(ci,P)
    try:
        p=subprocess.run([exe],input=text,text=True,capture_output=True,timeout=remaining)
    except subprocess.TimeoutExpired:
        print("resume at zero-based index",i,flush=True)
        break
    assert p.returncode==0,(i,p.returncode,p.stderr)
    head,*rows=[tuple(map(int,line.split())) for line in p.stdout.splitlines()]
    assert len(rows)==6 and head[1]==mass
    if i<3: assert tuple(v[0] for v in rows)==ref[ci]
    ratios=[Fraction(M*M,L*R) if n else None for n,L,M,R,*_ in rows]
    j=min((j for j in range(6) if ratios[j] is not None),key=ratios.__getitem__)
    count=sum(v[0] for v in rows)
    aggregate[ci]+=count
    print(i,"seed",ci,"powers",P,"terms",head[0],"triples",count,
          "minima",",".join(str(v) if v is not None else "-" for v in ratios),
          "closest",j,rows[j][4:],rows[j][1:4],"sec",round(time.monotonic()-start,1),flush=True)
    if ratios[j]<1:
        print("STRICT DEFICIT",i,ci,P,j,rows[j],flush=True)
        break
else:
    print("ALL COMPLETE; triple totals by seed",aggregate,flush=True)
    os.unlink(jobfile);os.unlink(exe);os.rmdir(workspace)
```
