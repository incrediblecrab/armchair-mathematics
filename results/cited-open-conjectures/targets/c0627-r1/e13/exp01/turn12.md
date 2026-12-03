```python
import os
import shutil
import subprocess
import tempfile
from functools import lru_cache

import networkx as nx
import numpy as np

# Continue the unrestricted Hall-cut search using a graded relaxation.
# d = sum(max(3-h_ij,0)) ranges from 0 to 39; the total excess above 3
# is exactly d+6. A cut spending deficit in one rectangle reduces the
# deficit available in disjoint rectangles, and likewise for excess.
# No support, positions of exceptional cells, or actual degrees are fixed.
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
assert len(set(open_phys)) == len(open_phys) == 244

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
using S=short;
using Table=array<S,1024>;
struct Box{Table lo{},hi{};};
struct Cut{S z,t;};
struct Clause{bool built=false,bad=false;vector<Cut> cuts;};
struct Class{P f;vector<int> valid;};
struct Task{int a,b,phys;};
int area[1024],side[32],D,local,limit,answer[25],nm;
long long visits=0,forced=0,contr=0;
vector<P> V;
vector<array<int,32>> sub;
vector<Clause> cache;
vector<Class> labels;
vector<vector<int>> orbit;
vector<Task> tasks;
const vector<int> *rr,*cc;
Box base;
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
double stop;
int id(int i,int j){return (i<<5)+j;}
void classes(P f,int pos){
    if(pos<5){
        for(int i=0;i<=(pos?f[pos-1]:4);i++){f[pos]=i;classes(f,pos+1);}return;
    }
    int l=0,u=0;
    for(int t:f)l+=max(5,8*t),u+=min(35,8*t+7);
    if(l>81||u<81)return;
    vector<int> lab;reverse(f.begin(),f.end());
    do{
        if(f[1]<f[2]||f[2]<f[3])continue;
        Class g{f,{}};
        for(int r=0;r<nm;r++){
            bool ok=true;
            for(int i=0;i<5;i++)if(V[r][i]>min(35,8*f[i]+7))ok=false;
            if(ok)g.valid.push_back(r);
        }
        lab.push_back(labels.size());labels.push_back(move(g));
    }while(next_permutation(f.begin(),f.end()));
    orbit.push_back(move(lab));
}
void init(){
    for(int t=0;t<8;t++)for(int a=(8-t)%8;a<=35;a+=8)
    for(int b=t;b<=35;b+=8)for(int c=t;c<=35;c+=8)for(int d=t;d<=35;d+=8){
        int e=48-a-b-c-d;
        if(e>=0&&e<=35&&e%8==(16-2*t)%8)V.push_back({a,b,c,d,e});
    }
    nm=V.size();cache.resize(nm*nm);
    for(P v:V){
        array<int,32>s{};
        for(int m=1;m<32;m++)s[m]=s[m&(m-1)]+v[__builtin_ctz(unsigned(m))];
        sub.push_back(s);
    }
    for(int m=0;m<32;m++)side[m]=__builtin_popcount(unsigned(m));
    for(int i=1;i<32;i++)for(int j=1;j<32;j++){
        int z=id(i,j),a=area[z]=side[i]*side[j];
        base.lo[z]=max(0,81-7*(25-a));base.hi[z]=min(7*a,81);
        if(side[i]>=4&&side[j]>=4&&a<25)base.hi[z]=min<int>(base.hi[z],a==16?73:76);
    }
    classes(P{},0);
    if(nm!=561||orbit.size()!=39||labels.size()!=292)abort();
}
Clause& clause(int r,int c){
    Clause &p=cache[r*nm+c];if(p.built)return p;p.built=true;
    for(int i=1;i<32;i++)for(int j=1;j<32;j++){
        int z=id(i,j),t=sub[r][i]+sub[c][j]-48;
        if(t<=base.lo[z])continue;
        if(t>base.hi[z]){p.bad=true;p.cuts.clear();return p;}
        bool keep=true;
        for(int k=0;k<5;k++){
            if((i>>k&1)?!V[r][k]:V[r][k]>=7*side[j])keep=false;
            if((j>>k&1)?!V[c][k]:V[c][k]>=7*side[i])keep=false;
        }
        if(keep)p.cuts.push_back({(S)z,(S)t});
    }
    return p;
}
inline void addrel(Box &x,int a,int b,int c){
    x.lo[c]=max<int>(x.lo[c],x.lo[a]+x.lo[b]);
    x.hi[c]=min<int>(x.hi[c],x.hi[a]+x.hi[b]);
    x.lo[a]=max<int>(x.lo[a],x.lo[c]-x.hi[b]);
    x.hi[a]=min<int>(x.hi[a],x.hi[c]-x.lo[b]);
    x.lo[b]=max<int>(x.lo[b],x.lo[c]-x.hi[a]);
    x.hi[b]=min<int>(x.hi[b],x.hi[c]-x.lo[a]);
}
bool prop(Box &x,int passes){
    for(int pass=0;pass<passes;pass++){
        for(int m=1;m<32;m++){
            int p=m&(m-1),q=m^p;
            if(!p)continue;
            for(int j=1;j<32;j++){
                addrel(x,id(p,j),id(q,j),id(m,j));
                addrel(x,id(j,p),id(j,q),id(j,m));
            }
        }
        for(int i=1;i<32;i++)for(int j=1;j<32;j++){
            if(i<16)addrel(x,id(i,j),id(31^i,j),id(31,j));
            if(j<16)addrel(x,id(i,j),id(i,31^j),id(i,31));
        }
        Table deficit{},excess{};
        for(int i=1;i<32;i++)for(int j=1;j<32;j++){
            int z=id(i,j),p=i&(i-1),q=j&(j-1),g=3*area[z];
            if(x.lo[z]>x.hi[z])return false;
            deficit[z]=max({0,g-x.hi[z],deficit[id(p,j)]+deficit[id(i^p,j)],
                            deficit[id(i,q)]+deficit[id(i,j^q)]});
            excess[z]=max({0,x.lo[z]-g,excess[id(p,j)]+excess[id(i^p,j)],
                           excess[id(i,q)]+excess[id(i,j^q)]});
        }
        if(deficit[1023]>D||excess[1023]>D+6)return false;
        for(int i=1;i<32;i++)for(int j=1;j<32;j++){
            int z=id(i,j),g=3*area[z],u=31^i,v=31^j;
            // Two disjoint rectangular partitions of the complement.
            int d=max(deficit[id(u,31)]+deficit[id(i,v)],
                      deficit[id(31,v)]+deficit[id(u,j)]);
            int e=max(excess[id(u,31)]+excess[id(i,v)],
                      excess[id(31,v)]+excess[id(u,j)]);
            x.lo[z]=max<int>(x.lo[z],g+excess[z]+d-D);
            x.hi[z]=min<int>(x.hi[z],g-deficit[z]-e+D+6);
            if(x.lo[z]>x.hi[z])return false;
        }
    }
    return true;
}
vector<int> ranked(const Box &x,const vector<int>& ids,bool row){
    int l[5],u[5],mid[5],s=0;
    for(int i=0;i<5;i++){
        int z=row?id(1<<i,31):id(31,1<<i);
        l[i]=x.lo[z];u[i]=x.hi[z];s+=(mid[i]=l[i]+u[i]);
    }
    vector<pair<int,int>> scored;
    for(int r:ids){
        int n=0;bool ok=true;
        for(int i=0;i<5;i++){
            int v=V[r][i];if(v>u[i]){ok=false;break;}
            n+=abs(s*v-48*mid[i])+5*s*max(0,v-l[i]);
        }
        if(ok)scored.push_back({n,r});
    }
    sort(scored.begin(),scored.end());
    vector<int> result;for(auto p:scored)result.push_back(p.second);return result;
}
// 0=closed, 1=explicit avoiding matrix, -1=not closed in the allowance.
int dfs(Box &x,bool root){
    if(++local>limit)return -1;
    if(((++visits)&255)==0&&sec()>stop)return -1;
    if(!prop(x,root?2:1)){contr++;return 0;}
    auto rv=ranked(x,*rr,true),cv=ranked(x,*cc,false);
    int nr=rv.size(),nc=cv.size(),winner=-1,best=2000,quality=-1;
    for(int rad=0;rad<max(nr,nc);rad++){
        for(int a=0;a<=rad&&a<nr;a++)for(int b=a==rad?0:rad;b<=rad&&b<nc;b++){
            int r=rv[a],c=cv[b];
            Clause &p=clause(r,c);if(p.bad)continue;
            int n=0,s=0;bool blocked=false;
            for(auto [z,t]:p.cuts){
                if(x.hi[z]<t){blocked=true;break;}
                if(x.lo[z]<t){n++;s+=x.hi[z]-t+1;}
            }
            if(blocked)continue;
            if(!n){forced++;return 0;}
            if(n<best||(n==best&&s>quality))best=n,quality=s,winner=r*nm+c;
        }
        if(winner>=0&&rad>=(best<4?3:6))break;
    }
    if(winner>=0){
        vector<Cut> cuts;
        for(auto e:cache[winner].cuts)if(x.lo[e.z]<e.t)cuts.push_back(e);
        sort(cuts.begin(),cuts.end(),[&](Cut a,Cut b){
            return (a.t-x.lo[a.z])*(1+x.hi[b.z]-x.lo[b.z])<
                   (b.t-x.lo[b.z])*(1+x.hi[a.z]-x.lo[a.z]);
        });
        for(auto [z,t]:cuts){
            Box y=x;y.hi[z]=t-1;
            int k=dfs(y,false);if(k)return k;
            x.lo[z]=t;
        }
        return 0;
    }
    int z=-1;
    for(int i=0;i<5;i++)for(int j=0;j<5;j++){
        int q=id(1<<i,1<<j);
        if(x.lo[q]<x.hi[q]&&(z<0||x.hi[q]-x.lo[q]>x.hi[z]-x.lo[z]))z=q;
    }
    if(z>=0){
        int mid=(x.lo[z]+x.hi[z])/2;
        Box y=x;y.hi[z]=mid;
        int k=dfs(y,false);if(k)return k;x.lo[z]=mid+1;return dfs(x,false);
    }
    int d=0;
    for(int i=0;i<5;i++)for(int j=0;j<5;j++){
        answer[5*i+j]=x.lo[id(1<<i,1<<j)];d+=max(0,3-answer[5*i+j]);
    }
    if(d>D)return 0;
    for(int i=1;i<32;i++)for(int j=1;j<32;j++){
        int t=0;for(int a=0;a<5;a++)if(i>>a&1)for(int b=0;b<5;b++)if(j>>b&1)t+=answer[5*a+b];
        if(t<x.lo[id(i,j)]||t>x.hi[id(i,j)])return 0;
    }
    return 1;
}
int run(Task t){
    Box x=base;
    rr=&labels[t.a].valid;cc=&labels[t.b].valid;local=0;
    for(int i=0;i<5;i++){
        int a=labels[t.a].f[i],b=labels[t.b].f[i],p=id(1<<i,31),q=id(31,1<<i);
        x.lo[p]=max(5,8*a);x.hi[p]=min(35,8*a+7);
        x.lo[q]=max(5,8*b);x.hi[q]=min(35,8*b+7);
    }
    return dfs(x,true);
}
int main(){
    init();vector<int> open;int k;while(cin>>k)open.push_back(k);
    int p=0;for(int a=0;a<39;a++)for(int b=0;b<=a;b++,p++)
        if(binary_search(open.begin(),open.end(),p))for(int r:orbit[a])for(int c:orbit[b])
            if(a!=b||c<=r)tasks.push_back({r,c,p});
    printf("reopened labelled floor boxes %zu across %zu physical classes\n",tasks.size(),open.size());
    vector<int> full;
    stop=sec()+230;
    // First dispose of cheap boxes with no dispersion restriction at all.
    D=39;limit=4;
    for(int i=0;i<(int)tasks.size();i++){
        if(sec()>stop||run(tasks[i])<0)full.push_back(i);
        else if(local<=limit&&accumulate(answer,answer+25,0)==81){
            // Only dfs return code can certify an object; do not infer one
            // from incidental contents of the completion buffer.
            int ans=run(tasks[i]);if(ans==1){printf("AVOID");for(int a:answer)printf(" %d",a);puts("");return 0;}
        }
    }
    printf("cheap unrestricted pass: closed %zu/%zu reopened labelled boxes, %.2fs\n",
           tasks.size()-full.size(),tasks.size(),sec());fflush(stdout);
    for(int d:{10,15,19,22,25,28,31,34,37,39}){
        if(sec()>stop)break;
        D=d;vector<int> todo=full;
        for(int lim:{4,32,256,4096,1000000000}){
            limit=lim;vector<int> left;
            for(int i:todo){
                if(sec()>=stop){left.push_back(i);continue;}
                int ans=run(tasks[i]);
                if(ans==1){printf("AVOID");for(int a:answer)printf(" %d",a);puts("");return 0;}
                if(ans<0)left.push_back(i);
            }
            todo.swap(left);
            if(todo.empty()||sec()>=stop)break;
        }
        printf("deficit <= %d: %s, open labelled boxes %zu; cumulative nodes %lld, common-pair leaves %lld, inconsistent prunes %lld, %.2fs\n",
               d,todo.empty()?"CLOSED":"PARTIAL",todo.size(),visits,forced,contr,sec());fflush(stdout);
        if(!todo.empty())break;
    }
}
'''
# Keep the unrestricted pass's three solver statuses separate.
old = '''if(sec()>stop||run(tasks[i])<0)full.push_back(i);
        else if(local<=limit&&accumulate(answer,answer+25,0)==81){
            // Only dfs return code can certify an object; do not infer one
            // from incidental contents of the completion buffer.
            int ans=run(tasks[i]);if(ans==1){printf("AVOID");for(int a:answer)printf(" %d",a);puts("");return 0;}
        }'''
new = '''if(sec()>stop){full.push_back(i);continue;}
        int ans=run(tasks[i]);
        if(ans<0)full.push_back(i);
        if(ans==1){printf("AVOID");for(int a:answer)printf(" %d",a);puts("");return 0;}'''
assert src.count(old) == 1
src = src.replace(old,new)
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as tmp:
    path = os.path.join(tmp,"dispersion")
    subprocess.run([cc,"-O3","-march=native","-std=c++17","-x","c++","-","-o",path],
                   input=src,text=True,check=True)
    job = subprocess.run([path],input=" ".join(map(str,open_phys)),text=True,
                         capture_output=True,check=True,timeout=255)
print(job.stdout,flush=True)

# Exact populations of the proved no-avoidance dispersion strata.
dp={(0,0):1}
for _ in range(25):
    nd={}
    for (n,d),w in dp.items():
        for h in range(min(7,81-n)+1):
            key=n+h,d+max(0,3-h)
            nd[key]=nd.get(key,0)+w
    dp=nd
hist=[dp.get((81,d),0) for d in range(40)]
assert sum(hist)==1117209240001204725900
for line in job.stdout.splitlines():
    if line.startswith("deficit <=") and "CLOSED" in line:
        d=int(line.split()[2][:-1])
        print("all",sum(hist[:d+1]),"labelled matrices with deficit <=",d,"certified")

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
        for k in range(25):
            M=2*h+1
            M.flat[k]-=1
            assert M.sum()==186 and M.max()<=15
            n,w=check(M,16)
            print("omit",divmod(k,5),"feasible pairs",n,
                  "profile and indexed contribution" if n else "exact N96",
                  w if n else 0,flush=True)
```
