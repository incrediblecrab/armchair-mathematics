```python
import os
import math
import shutil
import subprocess
import tempfile
from functools import lru_cache

import networkx as nx
import numpy as np

# Resume precisely the 260 unresolved sorted floor-class pairs from turn 9.
# With ties in floor(degree/8), all assignments giving the same labelled
# floor vector are covered by one box: do not impose an unjustified ordering
# of the actual degrees of exceptional labels. Compile the surviving cuts of
# EVERY margin pair at the root of each box; descendants reuse these clauses.
remaining = list(map(int, """
4 5 11 12 13 14 16 17 18 19 20 22 23 24 25 26 27 29 30 31 32 33 34 35 37 38 40 41 42 43 47 49 50 51 52 59 60 61 62 68 70 71 72 73 74 80 82 83 84 85 86 90 92 93 95 96 97 98 99 103 104 107 109 110 111 112 113 118 120 121 122 124 125 126 127 128 129 130 132 133 134 135 137 138 139 140 141 142 143 144 145 147 148 149 150 151 154 155 157 158 159 160 161 165 166 167 168 169 170 173 175 176 177 178 183 186 188 212 214 215 216 217 218 223 225 226 227 228 233 235 236 237 238 243 244 246 247 248 254 255 257 258 259 260 261 262 263 265 266 267 268 269 270 271 274 275 278 280 281 282 283 284 289 291 292 293 294 302 304 305 306 307 313 315 316 317 322 327 329 330 331 332 333 337 338 340 342 347 350 356 357 358 408 411 412 413 414 437 439 440 441 442 450 457 467 469 470 471 472 480 482 500 501 502 503 504 512 513 518 530 532 533 534 535 536 540 541 543 544 545 550 565 566 567 568 573 576 578 600 602 603 632 634 635 636 637 638 645 668 670 671 672 673 681 705 707 708 710 715 718
""".split()))
assert len(set(remaining)) == len(remaining) == 260

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using P=array<int,5>;
struct Cl{P f;vector<int> valid;};
struct Task{int a,b,phys;};
struct Cut{short z,t;};
using Clause=vector<Cut>;
struct Box{alignas(64) short l[1024]{},u[1024]{};};
struct Part{int a,b,c;};
vector<Part> parts;
vector<P> margins,sortedc;
vector<array<short,32>> sums;
vector<Cl> cl;
vector<vector<int>> orbit;
vector<Clause> base,core;
vector<Task> tasks;
Box initial;
int result[25],countm;
long long visits=0,local=0,budget,zero=0,inconsistent=0;
auto beginT=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-beginT).count();}
double deadline;
int pc(int i){return __builtin_popcount((unsigned)i);}
int id(int i,int j){return 32*i+j;}
void mkclass(P f,int pos){
    if(pos<5){
        for(int i=0;i<=(pos?f[pos-1]:4);i++){f[pos]=i;mkclass(f,pos+1);}return;
    }
    int l=0,u=0;
    for(int t:f)l+=max(5,8*t),u+=min(35,8*t+7);
    if(l>81||u<81)return;
    sortedc.push_back(f);
    vector<int> v;
    reverse(f.begin(),f.end());
    do{
        if(f[1]<f[2]||f[2]<f[3])continue;
        Cl c{f,{}};
        for(int i=0;i<countm;i++){
            bool ok=true;
            for(int j=0;j<5;j++)if(margins[i][j]>min(35,8*f[j]+7))ok=false;
            if(ok)c.valid.push_back(i);
        }
        v.push_back(cl.size());cl.push_back(move(c));
    }while(next_permutation(f.begin(),f.end()));
    orbit.push_back(move(v));
}
void init(){
    for(int m=1;m<32;m++){
        for(int a=(m-1)&m;a;a=(a-1)&m)if(a<(a^m))parts.push_back({a,m^a,m});
    }
    for(int t=0;t<8;t++)for(int a=(8-t)%8;a<=35;a+=8)
    for(int b=t;b<=35;b+=8)for(int c=t;c<=35;c+=8)for(int d=t;d<=35;d+=8){
        int e=48-a-b-c-d;
        if(e<0||e>35||e%8!=(16-2*t)%8)continue;
        margins.push_back({a,b,c,d,e});
    }
    countm=margins.size();
    for(auto &v:margins){
        array<short,32>s{};
        for(int i=1;i<32;i++)s[i]=s[i&(i-1)]+v[__builtin_ctz(unsigned(i))];
        sums.push_back(s);
    }
    for(int i=1;i<32;i++)for(int j=1;j<32;j++){
        int a=pc(i)*pc(j),z=id(i,j);
        initial.l[z]=max(0,81-7*(25-a));initial.u[z]=min(7*a,81);
        if(pc(i)>=4&&pc(j)>=4&&a<25)initial.u[z]=min<int>(initial.u[z],a==16?73:76);
    }
    base.resize(countm*countm);
    // Precompile exact Hall clauses. Sentinel z=-1 means this pair cannot
    // be routed anywhere in the avoiding search domain.
    for(int r=0;r<countm;r++)for(int c=0;c<countm;c++){
        Clause &p=base[r*countm+c];
        for(int i=1;i<32;i++)for(int j=1;j<32;j++){
            int t=sums[r][i]+sums[c][j]-48,z=id(i,j);
            if(t<=initial.l[z])continue;
            if(t>initial.u[z]){p.assign(1,Cut{-1,0});goto done;}
            bool ok=true;
            for(int k=0;k<5;k++){
                if((i>>k&1)?!margins[r][k]:margins[r][k]>=7*pc(j))ok=false;
                if((j>>k&1)?!margins[c][k]:margins[c][k]>=7*pc(i))ok=false;
            }
            if(ok)p.push_back({(short)z,(short)t});
        }
        done:;
    }
    mkclass(P{},0);
    if(sortedc.size()!=39||cl.size()!=292)abort();
}
// All 32 column masks in a row-mask split are propagated in parallel.
// Two sweeps suffice for sound bounds; no fixpoint assumption is made.
bool oned(Box &x){
    for(auto [i,j,k]:parts){
        const int a=32*i,b=32*j,c=32*k;
        int bad=0;
        for(int m=0;m<32;m++){
            short l=max<int>(x.l[c+m],x.l[a+m]+x.l[b+m]);
            short u=min<int>(x.u[c+m],x.u[a+m]+x.u[b+m]);
            short al=max<int>(x.l[a+m],l-x.u[b+m]),au=min<int>(x.u[a+m],u-x.l[b+m]);
            short bl=max<int>(x.l[b+m],l-au),bu=min<int>(x.u[b+m],u-al);
            bad|=int(al>au)|int(bl>bu)|int(l>u);
            x.l[a+m]=al;x.u[a+m]=au;x.l[b+m]=bl;x.u[b+m]=bu;x.l[c+m]=l;x.u[c+m]=u;
        }
        if(bad)return false;
    }
    for(int i=1;i<32;i++)for(int k=1;k<3;k++)if((i&(3<<k))==(2<<k)){
        int a=id(i^(3<<k),31),b=id(i,31);
        x.l[a]=max(x.l[a],x.l[b]);x.u[b]=min(x.u[b],x.u[a]);
        if(x.l[a]>x.u[a]||x.l[b]>x.u[b])return false;
    }
    return true;
}
void tr(const Box &x,Box &y){
    for(int i=0;i<32;i+=8)for(int j=0;j<32;j+=8)
        for(int a=i;a<i+8;a++)for(int b=j;b<j+8;b++){
            y.l[id(b,a)]=x.l[id(a,b)];y.u[id(b,a)]=x.u[id(a,b)];
        }
}
bool prop(Box &x,int reps){
    Box y;
    for(int i=0;i<reps;i++){
        if(!oned(x))return false;
        tr(x,y);if(!oned(y))return false;tr(y,x);
    }
    return true;
}
// All surviving clauses are necessary for avoidance. A universal feasible
// pair refutes it. If several blockers are available, branch disjointly on
// the FIRST violated cut, without needing parent fixpoint propagation.
int dfs(Box &x,const vector<int>& ids,bool root){
    local++;visits++;
    if(local>budget||((visits&127)==0&&sec()>deadline))return -1;
    if(!root&&!prop(x,2)){inconsistent++;return 0;}
    int best=10000,quality=-1,pick=-1;
    vector<int> live;live.reserve(ids.size());
    for(int p:ids){
        int n=0,s=0;bool blocked=false;
        for(auto [z,t]:core[p]){
            if(x.u[z]<t){blocked=true;break;}
            if(x.l[z]<t){n++;s+=x.u[z]-t+1;}
        }
        if(blocked)continue;
        if(!n){zero++;return 0;}
        live.push_back(p);
        if(n<best||(n==best&&s>quality))best=n,quality=s,pick=p;
    }
    if(pick>=0){
        Clause opts;
        for(auto e:core[pick])if(x.l[e.z]<e.t)opts.push_back(e);
        sort(opts.begin(),opts.end(),[&](Cut a,Cut b){
            return (a.t-x.l[a.z])*(1+x.u[b.z]-x.l[b.z])<
                   (b.t-x.l[b.z])*(1+x.u[a.z]-x.l[a.z]);
        });
        for(auto [z,t]:opts){
            Box y=x;y.u[z]=t-1;
            int k=dfs(y,live,false);if(k)return k;
            x.l[z]=t;
        }
        return 0;
    }
    int q=-1;
    for(int i=0;i<5;i++)for(int j=0;j<5;j++){
        int z=id(1<<i,1<<j);
        if(x.l[z]<x.u[z]&&(q<0||x.u[z]-x.l[z]>x.u[q]-x.l[q]))q=z;
    }
    if(q>=0){
        int mid=(x.l[q]+x.u[q])/2;Box y=x;y.u[q]=mid;
        int k=dfs(y,live,false);if(k)return k;
        x.l[q]=mid+1;return dfs(x,live,false);
    }
    // Explicit membership check, independent of propagation to a fixpoint.
    int ss[32][32]{};
    for(int i=1;i<32;i++)for(int j=1;j<32;j++){
        int s=0;for(int a=0;a<5;a++)if(i>>a&1)for(int b=0;b<5;b++)if(j>>b&1)s+=x.l[id(1<<a,1<<b)];
        if(s<x.l[id(i,j)]||s>x.u[id(i,j)])return 0;
        ss[i][j]=s;
    }
    if(ss[31][31]!=81)abort();
    for(int i=0;i<5;i++)for(int j=0;j<5;j++)result[5*i+j]=ss[1<<i][1<<j];
    return 1;
}
int run(Task task){
    Box x=initial;
    auto &r=cl[task.a],&c=cl[task.b];
    for(int i=0;i<5;i++){
        int a=id(1<<i,31),b=id(31,1<<i);
        x.l[a]=max(5,8*r.f[i]);x.u[a]=min(35,8*r.f[i]+7);
        x.l[b]=max(5,8*c.f[i]);x.u[b]=min(35,8*c.f[i]+7);
    }
    local=0;
    if(!prop(x,4)){inconsistent++;return 0;}
    core.clear();
    auto ranked=[&](const Cl& g,bool row){
        vector<pair<int,int>> vv;
        for(int r:g.valid){
            int d=0;
            for(int i=0;i<5;i++){
                int z=row?id(1<<i,31):id(31,1<<i);
                int v=margins[r][i];
                d+=abs(54*v-16*(x.l[z]+x.u[z]))+100*max(0,v-x.l[z]);
            }
            vv.push_back({d,r});
        }
        sort(vv.begin(),vv.end());return vv;
    };
    auto rv=ranked(r,true),cv=ranked(c,false);
    Clause tmp;
    for(auto [_,a]:rv)for(auto [__,b]:cv){
        auto &p=base[a*countm+b];
        if(!p.empty()&&p[0].z<0)continue;
        bool blocked=false;tmp.clear();
        for(auto e:p){
            if(x.u[e.z]<e.t){blocked=true;break;}
            if(x.l[e.z]<e.t)tmp.push_back(e);
        }
        if(blocked)continue;
        if(tmp.empty()){zero++;return 0;}
        core.push_back(tmp);
    }
    vector<int> ids(core.size());iota(ids.begin(),ids.end(),0);
    sort(ids.begin(),ids.end(),[](int a,int b){return core[a].size()<core[b].size();});
    return dfs(x,ids,true);
}
int main(){
    init();
    vector<int> pp;int k;
    while(cin>>k)pp.push_back(k);
    int ix=0;
    for(int i=0;i<39;i++)for(int j=0;j<=i;j++,ix++)
        if(binary_search(pp.begin(),pp.end(),ix))for(int a:orbit[i])for(int b:orbit[j])
            if(i!=j||b<=a)tasks.push_back({a,b,ix});
    vector<int> todo(tasks.size());iota(todo.begin(),todo.end(),0);
    printf("previously unresolved physical classes %zu; labelled floor boxes after tied-degree reduction %zu; precompiled margins %d\n",
           pp.size(),tasks.size(),countm);fflush(stdout);
    deadline=sec()+232;
    for(long long lim:{24LL,160LL,1200LL,10000LL,100000LL,1000000000LL}){
        vector<int> unresolved;budget=lim;
        for(int t:todo){
            if(sec()>=deadline){unresolved.push_back(t);continue;}
            int k=run(tasks[t]);
            if(k==1){printf("AVOID");for(int a:result)printf(" %d",a);puts("");return 0;}
            if(k<0)unresolved.push_back(t);
        }
        todo.swap(unresolved);
        int n[780]{};for(int t:todo)n[tasks[t].phys]++;
        int open=0;for(int v:n)open+=v!=0;
        printf("node allowance %lld: physical classes closed %d/780; unresolved labelled boxes %zu/%zu; visits %lld universal %lld infeasible %lld elapsed %.2f\n",
               lim,780-open,todo.size(),tasks.size(),visits,zero,inconsistent,sec());fflush(stdout);
        if(todo.empty()||sec()>=deadline)break;
    }
    int n[780]{};for(int t:todo)n[tasks[t].phys]++;
    printf("OPEN-PHYSICAL");for(int i=0;i<780;i++)if(n[i])printf(" %d:%d",i,n[i]);puts("");
    // Compact deterministic resume bitmap, low bit of each hex nibble first.
    vector<int> bits((tasks.size()+3)/4);
    for(int t:todo)bits[t/4]|=1<<(t%4);
    printf("OPEN-HEX ");for(int b:bits)printf("%x",b);puts("");
}
'''
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as tmp:
    path = os.path.join(tmp, "residual")
    subprocess.run([cc,"-O3","-march=native","-std=c++17","-x","c++","-","-o",path],
                   input=src,text=True,check=True)
    job = subprocess.run([path],input=" ".join(map(str,remaining)),capture_output=True,
                         text=True,check=True,timeout=265)
print(job.stdout,flush=True)

A=np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1]])
B=np.array([[(m>>j)&1 for j in range(5)] for m in range(32)])
def comps(n,d):
    if d==1:
        yield (n,)
    else:
        for i in range(n+1):
            for z in comps(n-i,d-1):
                yield (i,)+z
@lru_cache(None)
def margins(q):
    v=[]
    for t in range(q):
        b=np.array([(-t)%q,t,t,t,(-2*t)%q])
        for z in comps((6*q-int(b.sum()))//q,5):
            v.append(b+q*np.array(z))
    v=np.array(v)
    assert np.all(v.sum(1)==6*q) and not np.any((v@A)%q)
    return v,v@B.T
def check(H,q):
    v,s=margins(q)
    ci=np.flatnonzero(np.all(v<=H.sum(0),axis=1))
    hj=H@B.T
    count,first=0,None
    for i in np.flatnonzero(np.all(v<=H.sum(1),axis=1)):
        ub=np.minimum(v[i,:,None],hj).sum(0)
        js=ci[np.all(s[ci]<=ub,axis=1)]
        count+=len(js)
        if first is None and len(js):
            first=(v[i],v[js[0]])
    if first is None:
        return 0,None
    r,c=first
    g=nx.DiGraph()
    for i in range(5):
        g.add_edge(10,i,capacity=int(r[i]))
        g.add_edge(i+5,11,capacity=int(c[i]))
        for j in range(5):
            g.add_edge(i,j+5,capacity=int(H[i,j]))
    f,flow=nx.maximum_flow(g,10,11)
    x=np.array([[flow[i][j+5] for j in range(5)] for i in range(5)])
    assert f==x.sum()==6*q and np.all((0<=x)&(x<=H))
    assert not np.any((x.sum(0)@A)%q) and not np.any((x.sum(1)@A)%q)
    return count,(x.tolist(),math.prod(math.comb(int(a),int(b)) for a,b in zip(H.flat,x.flat)))
for line in job.stdout.splitlines():
    if line.startswith("AVOID "):
        h=np.array(list(map(int,line.split()[1:]))).reshape(5,5)
        assert h.sum()==81 and np.all((0<=h)&(h<=7)) and check(h,8)==(0,None)
        print("independent exact N48=0: h =",h.tolist(),flush=True)
        for i in range(25):
            M=2*h+1
            M.flat[i]-=1
            assert M.sum()==186 and M.max()<=15
            n,w=check(M,16)
            print("omit",divmod(i,5),"feasible pairs",n,
                  "profile and indexed contribution" if n else "exact N96",
                  w if n else 0,flush=True)
```
