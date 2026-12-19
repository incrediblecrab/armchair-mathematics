```python
import base64
import math
import os
import shutil
import subprocess
import tempfile
import zlib
from functools import lru_cache

import networkx as nx
import numpy as np

# Strengthen the symbolic branches: choose a *maximally violated* cut.
# In a maximum flow attaining that cut all I x J edges are saturated,
# and no flow goes through Ic x Jc. The two remaining rectangles must
# separately route their prescribed demands. This yields exact difference
# inequalities, not just individual strip bounds.
open_phys = list(map(int, """
4 5 11 12 13 14 16 17 18 19 20 22 23 25 26 27 29 30 31 32 33 34 35
38 40 41 42 43 47 49 50 51 52 59 60 61 62 68 70 71 73 80 82 83 84 85
86 90 92 93 95 96 97 98 99 103 104 107 109 110 111 112 113 118 120
121 122 124 125 126 127 128 129 130 132 133 134 135 137 138 140 141 142
143 144 145 148 149 150 151 154 155 157 158 159 160 161 165 166 168 169
170 173 175 176 178 183 186 212 214 215 216 217 218 223 225 226 227 228
233 235 236 237 238 243 244 246 247 248 254 255 257 258 259 260 261 262
263 265 266 267 268 269 270 271 274 275 278 280 281 282 283 284 289 291
292 302 304 305 306 307 313 315 316 317 322 327 329 330 331 332 337 338
340 347 356 357 358 408 411 413 437 439 440 441 442 450 457 467 469 470
471 472 480 482 500 501 502 503 504 512 513 518 530 532 533 534 535 536
540 541 543 544 545 550 565 566 567 568 573 576 578 600 602 603 632 634
635 636 637 638 645 668 670 671 672 673 681 705 707 708 710 715 718
""".split()))
assert sorted(set(open_phys)) == open_phys and len(open_phys) == 244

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
struct Box{alignas(64) short l[1024]{},u[1024]{};};
struct Cut{short z,t;};
struct Diff{short a,b; signed char k,l,eps;};
struct Info{bool built=false,bad=false;vector<Cut> cuts;};
struct Cl{P f;vector<int> valid;};
struct Task{int a,b,phys;};
struct Active{int r,c,z;};
int id(int i,int j){return 32*i+j;}
int pop[32],nm,local,budget,ans[25];
long long nodes=0,common=0,contr=0,rejected=0;
vector<P> V;
vector<array<short,32>> sub;
vector<Diff> dif[1024];
vector<Info> memo;
vector<Cl> cls;
vector<vector<int>> orbit;
vector<Task> tasks;
vector<int> rr,cc;
vector<Active> history;
Box base;
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
double deadline;
void mk(P f,int pos){
    if(pos<5){
        for(int i=0;i<=(pos?f[pos-1]:4);i++){f[pos]=i;mk(f,pos+1);}return;
    }
    int l=0,u=0;
    for(int t:f)l+=max(5,8*t),u+=min(35,8*t+7);
    if(l>81||u<81)return;
    vector<int> o;
    reverse(f.begin(),f.end());
    do{
        if(f[1]<f[2]||f[2]<f[3])continue;
        Cl c{f,{}};
        for(int r=0;r<nm;r++){
            bool ok=true;for(int j=0;j<5;j++)if(V[r][j]>min(35,8*f[j]+7))ok=false;
            if(ok)c.valid.push_back(r);
        }
        o.push_back(cls.size());cls.push_back(move(c));
    }while(next_permutation(f.begin(),f.end()));
    orbit.push_back(move(o));
}
void init(){
    for(int t=0;t<8;t++)for(int a=(8-t)%8;a<=35;a+=8)
    for(int b=t;b<=35;b+=8)for(int c=t;c<=35;c+=8)for(int d=t;d<=35;d+=8){
        int e=48-a-b-c-d;
        if(e>=0&&e<=35&&e%8==(16-2*t)%8)V.push_back({a,b,c,d,e});
    }
    nm=V.size();memo.resize(nm*nm);
    for(P v:V){
        array<short,32>s{};
        for(int i=1;i<32;i++)s[i]=s[i&(i-1)]+v[__builtin_ctz(unsigned(i))];
        sub.push_back(s);
    }
    for(int m=0;m<32;m++)pop[m]=__builtin_popcount(unsigned(m));
    for(int i=1;i<32;i++)for(int j=1;j<32;j++){
        int z=id(i,j),a=pop[i]*pop[j];
        base.l[z]=max(0,81-7*(25-a));base.u[z]=min(7*a,81);
        if(pop[i]>=4&&pop[j]>=4&&a<25)base.u[z]=min<int>(base.u[z],a==16?73:76);
        // Among maximizing cuts pick the smallest (cardinality, rectangle ID).
        // Removing K from I and adding L to J gives
        // h(I\K,L)-h(K,J) >= C(L)-R(K), strict if the competitor precedes z.
        for(int k=i;;k=(k-1)&i){
            for(int l=31^j;;l=(l-1)&(31^j)){
                if(k||l){
                    int q=id(i^k,j|l);
                    int eps=pop[k]>pop[l]||(pop[k]==pop[l]&&q<z);
                    dif[z].push_back({(short)id(i^k,l),(short)id(k,j),
                                      (signed char)k,(signed char)l,(signed char)eps});
                }
                if(!l)break;
            }
            if(!k)break;
        }
        // Removing L from J and adding K to I is the transposed comparison.
        // Mark this direction by encoding k as -1-k.
        for(int l=j;;l=(l-1)&j){
            for(int k=31^i;;k=(k-1)&(31^i)){
                if(k||l){
                    int q=id(i|k,j^l);
                    int eps=pop[l]>pop[k]||(pop[l]==pop[k]&&q<z);
                    dif[z].push_back({(short)id(k,j^l),(short)id(i,l),
                                      (signed char)(-1-k),(signed char)l,(signed char)eps});
                }
                if(!k)break;
            }
            if(!l)break;
        }
        // Cheap singleton-strip comparisons first.
        stable_sort(dif[z].begin(),dif[z].end(),[](Diff x,Diff y){
            return pop[x.k<0?-1-x.k:x.k]+pop[x.l]<pop[y.k<0?-1-y.k:y.k]+pop[y.l];
        });
    }
    mk(P{},0);
    if(nm!=561||orbit.size()!=39||cls.size()!=292)abort();
}
Info& info(int r,int c){
    auto &p=memo[r*nm+c];
    if(p.built)return p;
    p.built=true;
    for(int i=1;i<32;i++)for(int j=1;j<32;j++){
        int z=id(i,j),t=sub[r][i]+sub[c][j]-48;
        if(t<=base.l[z])continue;
        if(t>base.u[z]){p.bad=true;p.cuts.clear();return p;}
        bool good=true;
        for(int u=0;u<5;u++){
            if((i>>u&1)?!V[r][u]:V[r][u]>7*pop[j])good=false;
            if((j>>u&1)?!V[c][u]:V[c][u]>7*pop[i])good=false;
        }
        if(good)p.cuts.push_back({(short)z,(short)t});
    }
    return p;
}
inline int delta(const array<short,32>&r,const array<short,32>&c,const Diff&e){
    return (e.k<0?r[-1-e.k]-c[e.l]:c[e.l]-r[int(e.k)])+e.eps;
}
bool possible(const Box&x,int r,int c,int z){
    auto &rs=sub[r],&cs=sub[c];
    for(auto &e:dif[z])if(x.u[e.a]-x.l[e.b]<delta(rs,cs,e))return false;
    return true;
}
bool enforce(Box&x,Active a){
    auto &rs=sub[a.r],&cs=sub[a.c];
    for(auto &e:dif[a.z]){
        int d=delta(rs,cs,e);
        if(x.u[e.a]-x.l[e.b]<d)return false;
        x.l[e.a]=max<int>(x.l[e.a],x.l[e.b]+d);
        x.u[e.b]=min<int>(x.u[e.b],x.u[e.a]-d);
    }
    return true;
}
inline bool rel(Box &x,int a,int b,int c){
    x.l[c]=max<int>(x.l[c],x.l[a]+x.l[b]);x.u[c]=min<int>(x.u[c],x.u[a]+x.u[b]);
    if(x.l[c]>x.u[c])return false;
    x.l[a]=max<int>(x.l[a],x.l[c]-x.u[b]);x.u[a]=min<int>(x.u[a],x.u[c]-x.l[b]);
    if(x.l[a]>x.u[a])return false;
    x.l[b]=max<int>(x.l[b],x.l[c]-x.u[a]);x.u[b]=min<int>(x.u[b],x.u[c]-x.l[a]);
    return x.l[b]<=x.u[b];
}
bool prop(Box &x,bool root){
    for(int pass=0;pass<(root?3:2);pass++){
        for(auto a:history)if(!enforce(x,a))return false;
        for(int m=1;m<32;m++){
            int p=m&(m-1),q=p^m;
            if(!p)continue;
            for(int j=1;j<32;j++)
                if(!rel(x,id(p,j),id(q,j),id(m,j))||!rel(x,id(j,p),id(j,q),id(j,m)))return false;
        }
        for(int i=1;i<16;i++)for(int j=1;j<32;j++)
            if(!rel(x,id(i,j),id(31^i,j),id(31,j))||!rel(x,id(j,i),id(j,31^i),id(j,31)))return false;
        for(int m=1;m<32;m++)for(int k=1;k<3;k++)if((m&(3<<k))==(2<<k)){
            int p=m^(3<<k);
            for(int v=0;v<2;v++){
                int a=v?id(31,p):id(p,31),b=v?id(31,m):id(m,31);
                x.l[a]=max(x.l[a],x.l[b]);x.u[b]=min(x.u[b],x.u[a]);
                if(x.l[a]>x.u[a]||x.l[b]>x.u[b])return false;
            }
        }
        // Already-proved domains: any avoider has a zero and a seven.
        int nz=0,ns=0,p=0,q=0;
        for(int i=0;i<5;i++)for(int j=0;j<5;j++){
            int z=id(1<<i,1<<j);
            if(!x.l[z])nz++,p=z;
            if(x.u[z]==7)ns++,q=z;
        }
        if(!nz||!ns)return false;
        if(nz==1)x.u[p]=0;
        if(ns==1)x.l[q]=7;
    }
    return true;
}
vector<int> rankm(const Box &x,const vector<int>& ids,bool row){
    int l[5],u[5],mid[5],s=0;
    for(int j=0;j<5;j++){
        int z=row?id(1<<j,31):id(31,1<<j);
        l[j]=x.l[z];u[j]=x.u[z];s+=(mid[j]=l[j]+u[j]);
    }
    vector<pair<int,int>> scored;
    for(int r:ids){
        int n=0;bool ok=true;
        for(int j=0;j<5;j++){
            int v=V[r][j];if(v>u[j]){ok=false;break;}
            n+=abs(s*v-48*mid[j])+5*s*max(0,v-l[j]);
        }
        if(ok)scored.push_back({n,r});
    }
    sort(scored.begin(),scored.end());
    vector<int> ret;for(auto p:scored)ret.push_back(p.second);return ret;
}
int dfs(Box &x,bool root){
    if(++local>budget)return -1;
    if(((++nodes)&127)==0&&sec()>deadline)return -1;
    if(!prop(x,root)){contr++;return 0;}
    auto rv=rankm(x,rr,true),cv=rankm(x,cc,false);
    int nr=rv.size(),nc=cv.size(),br=-1,bc=-1;
    vector<Cut> best,opts;
    for(int rad=0;rad<max(nr,nc);rad++){
        for(int i=0;i<=rad&&i<nr;i++)for(int j=(i==rad?0:rad);j<=rad&&j<nc;j++){
            int r=rv[i],c=cv[j];auto &f=info(r,c);
            if(f.bad)continue;
            bool blocked=false;
            for(auto e:f.cuts)if(x.u[e.z]<e.t){blocked=true;break;}
            if(blocked)continue;
            opts.clear();
            for(auto e:f.cuts)if(x.l[e.z]<e.t){
                if(possible(x,r,c,e.z))opts.push_back(e);else rejected++;
                if(br>=0&&opts.size()>=best.size())break;
            }
            if(opts.empty()){common++;return 0;}
            if(br<0||opts.size()<best.size()){br=r;bc=c;best=opts;}
        }
        if(br>=0&&rad>=(best.size()<=2?3:6))break;
    }
    if(br>=0){
        for(auto e:best){
            Box y=x;y.u[e.z]=e.t-1;
            history.push_back({br,bc,e.z});
            int k=dfs(y,false);history.pop_back();if(k)return k;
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
        int k=dfs(y,false);if(k)return k;x.l[q]=mid+1;return dfs(x,false);
    }
    for(int i=0;i<5;i++)for(int j=0;j<5;j++)ans[5*i+j]=x.l[id(1<<i,1<<j)];
    for(int i=1;i<32;i++)for(int j=1;j<32;j++){
        int n=0;for(int a=0;a<5;a++)if(i>>a&1)for(int b=0;b<5;b++)if(j>>b&1)n+=ans[5*a+b];
        if(n<x.l[id(i,j)]||n>x.u[id(i,j)])return 0;
    }
    return 1;
}
int run(Task t){
    Box x=base;
    rr=cls[t.a].valid;cc=cls[t.b].valid;local=0;
    for(int i=0;i<5;i++){
        int p=id(1<<i,31),q=id(31,1<<i),a=cls[t.a].f[i],b=cls[t.b].f[i];
        x.l[p]=max(5,8*a);x.u[p]=min(35,8*a+7);
        x.l[q]=max(5,8*b);x.u[q]=min(35,8*b+7);
    }
    return dfs(x,true);
}
int main(){
    init();vector<int> open;int k;while(cin>>k)open.push_back(k);
    int ix=0;for(int i=0;i<39;i++)for(int j=0;j<=i;j++,ix++)
        if(binary_search(open.begin(),open.end(),ix))for(int r:orbit[i])for(int c:orbit[j])
            if(i!=j||c<=r)tasks.push_back({r,c,ix});
    if(tasks.size()!=11392)abort();
    vector<int> todo(tasks.size());iota(todo.begin(),todo.end(),0);
    deadline=sec()+236;
    for(int lim:{12,100,800,6000,50000,1000000000}){
        budget=lim;vector<int> left;
        for(int t:todo){
            if(sec()>=deadline){left.push_back(t);continue;}
            int k=run(tasks[t]);
            if(k==1){printf("AVOID");for(int a:ans)printf(" %d",a);puts("");return 0;}
            if(k<0)left.push_back(t);
        }
        todo.swap(left);int n[780]{};
        for(int t:todo)n[tasks[t].phys]++;
        printf("allowance %d: open boxes %zu/%zu, physical classes closed %d/780, nodes %lld, common pair %lld, infeasible %lld, maximal-cut rejections %lld, %.2fs\n",
               lim,todo.size(),tasks.size(),(int)count(n,n+780,0),nodes,common,contr,rejected,sec());
        fflush(stdout);
        if(todo.empty()||sec()>=deadline)break;
    }
    printf("OPEN");for(int t:todo)printf(" %d",t);puts("");
}
'''
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as tmp:
    path = os.path.join(tmp, "maxflow_branches")
    subprocess.run([cc,"-O3","-std=c++17","-x","c++","-","-o",path],
                   input=src,text=True,check=True)
    job = subprocess.run([path],input=" ".join(map(str,open_phys)),text=True,
                         capture_output=True,check=True,timeout=255)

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
        g.add_edge(5+i,11,capacity=int(c[i]))
        for j in range(5):
            g.add_edge(i,5+j,capacity=int(H[i,j]))
    f,flow=nx.maximum_flow(g,10,11)
    x=np.array([[flow[i][5+j] for j in range(5)] for i in range(5)])
    assert f==x.sum()==6*q and np.all((0<=x)&(x<=H))
    assert not np.any((x.sum(0)@A)%q) and not np.any((x.sum(1)@A)%q)
    return count,(x.tolist(),math.prod(math.comb(int(a),int(b)) for a,b in zip(H.flat,x.flat)))
for line in job.stdout.splitlines():
    p=line.split()
    if p[:1]==["OPEN"]:
        flags=np.zeros(11392,dtype=np.uint8)
        flags[list(map(int,p[1:]))]=1
        data=np.packbits(flags,bitorder="little").tobytes()
        print("resume bitmap (little-endian bits; zlib then base85):",
              base64.b85encode(zlib.compress(data,9)).decode())
    else:
        print(line,flush=True)
    if p[:1]==["AVOID"]:
        h=np.array(list(map(int,p[1:]))).reshape(5,5)
        assert h.sum()==81 and np.all((0<=h)&(h<=7)) and check(h,8)==(0,None)
        print("independent exact N48=0: h =",h.tolist(),flush=True)
        for k in range(25):
            M=2*h+1
            M.flat[k]-=1
            assert M.sum()==186 and M.max()<=15
            n,w=check(M,16)
            print("omit",divmod(k,5),"feasible pairs",n,
                  "profile and indexed contribution" if n else "exact N96",
                  w if n else 0,flush=True)
```
