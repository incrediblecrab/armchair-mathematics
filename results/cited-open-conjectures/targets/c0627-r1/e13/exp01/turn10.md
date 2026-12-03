```python
import math
import os
import shutil
import subprocess
import tempfile
from functools import lru_cache

import networkx as nx
import numpy as np

# Search entire support-size strata by symbolic capacity intervals. Unlike
# enumerating deficit placements, an interval box can be closed by one
# margin pair that works for every assignment in the box. Row-total bounds
# give stronger guarantees than simply taking cellwise minima.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
using P=array<int,5>;
using U=uint32_t;
using W=uint64_t;
using Labs=array<U,20>;
constexpr U ALL=(1u<<20)-1;
constexpr int K=10;
P lab[20],V[20][595],shape,answerrows;
int cnt,sz,trans[120][32],autsize;
U compat[20][595];
W ok[20][32][49][K];
struct Box{
    array<short,25> l{},u{};
    array<short,5> dl{},du{};
};
struct Bounds{
    alignas(32) short a[5][32],b[5][32];
    int excess;
    W rows[20][K],cols[20][K];
};
struct Shape{P s;int weight;};
vector<Shape> shapes;
int answer[25];
long long nodes,common,pruned,splits[2],completed,weightdone;
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
int pc(U x){return __builtin_popcount(x);}
int bit(U x){return __builtin_ctz(x);}
void init(){
    P p={0,1,2,3,4};int k=0,nl=0;
    do{
        for(int m=0;m<32;m++)for(int j=0;j<5;j++)
            if(m>>p[j]&1)trans[k][m]|=1<<j;
        if(p[1]<p[2]&&p[2]<p[3])lab[nl++]=p;
        k++;
    }while(next_permutation(p.begin(),p.end()));
    if(nl!=20||k!=120)abort();
    vector<P> v;
    for(int t=0;t<8;t++)for(int a=(8-t)%8;a<=48;a+=8)
    for(int b=t;a+b<=48;b+=8)for(int c=t;a+b+c<=48;c+=8)
    for(int d=t;a+b+c+d<=48;d+=8){
        int e=48-a-b-c-d;
        if(e%8==(16-2*t)%8)v.push_back({a,b,c,d,e});
    }
    if(v.size()!=595)abort();
    for(int a=0;a<20;a++)for(int i=0;i<595;i++){
        P &r=V[a][i];
        for(int j=0;j<5;j++)r[lab[a][j]]=v[i][j];
        for(int b=0;b<20;b++){
            const P &p=lab[b];int t=r[p[1]]%8;
            if((r[p[0]]+t)%8==0&&r[p[2]]%8==t&&r[p[3]]%8==t&&
               (r[p[4]]+2*t)%8==0)compat[a][i]|=1u<<b;
        }
        for(int m=0;m<32;m++){
            int t=0;for(int u=0;u<5;u++)if(m>>u&1)t+=r[u];
            for(int n=t;n<=48;n++)ok[a][m][n][i/64]|=W(1)<<(i%64);
        }
    }
}
void enumerate(int k,int lo,int rem){
    if(k<5){
        for(int m=lo;m<32;m++){
            int n=rem-pc(m);
            if(n>=0&&n<=5*(4-k)){shape[k]=m;enumerate(k+1,m,n);}
        }
        return;
    }
    if(rem)return;
    int a=0;
    for(int p=0;p<120;p++){
        P t;for(int i=0;i<5;i++)t[i]=trans[p][shape[i]];
        sort(t.begin(),t.end());
        if(t<shape)return;
        a+=(t==shape);
    }
    for(int i=0;i<5;){
        int j=i+1;while(j<5&&shape[j]==shape[i])j++;
        for(int x=2;x<=j-i;x++)a*=x;
        i=j;
    }
    if(14400%a)abort();
    shapes.push_back({shape,14400/a});
}
bool tighten(Box &x){
    bool ch=true;
    auto low=[&](short &a,int n){if(a<n){a=n;ch=true;}};
    auto high=[&](short &a,int n){if(a>n){a=n;ch=true;}};
    while(ch){
        ch=false;
        int dl=0,du=0;
        for(int i=0;i<5;i++){
            int l=0,u=0;
            for(int j=5*i;j<5*i+5;j++){l+=x.l[j];u+=x.u[j];}
            low(x.dl[i],l);high(x.du[i],u);
            if(x.dl[i]>x.du[i])return false;
            for(int j=5*i;j<5*i+5;j++){
                int oldlo=x.l[j],oldhi=x.u[j];
                low(x.l[j],x.dl[i]-u+oldhi);high(x.u[j],x.du[i]-l+oldlo);
                if(x.l[j]>x.u[j])return false;
            }
            dl+=x.dl[i];du+=x.du[i];
        }
        if(dl>81||du<81)return false;
        for(int i=0;i<5;i++){
            int l=x.dl[i],u=x.du[i];
            low(x.dl[i],81-du+u);high(x.du[i],81-dl+l);
            if(x.dl[i]>x.du[i])return false;
        }
    }
    return true;
}
void bounds(const Box&x,Bounds& f){
    int cl[5]={},cu[5]={};
    f.excess=accumulate(x.du.begin(),x.du.end(),-81);
    for(int i=0;i<5;i++){
        int l[32]={},u[32]={};
        for(int m=1;m<32;m++){
            int j=bit(m),p=m&(m-1);
            l[m]=l[p]+x.l[5*i+j];u[m]=u[p]+x.u[5*i+j];
        }
        for(int m=0;m<32;m++){
            f.a[i][m]=max<int>(l[m],x.dl[i]-u[31^m]);
            f.b[i][m]=max<int>(l[m],x.du[i]-u[31^m]);
        }
        for(int j=0;j<5;j++){cl[j]+=f.a[i][1<<j];cu[j]+=f.b[i][1<<j];}
    }
    for(int a=0;a<20;a++)for(int k=0;k<K;k++){
        W r=~W(0),c=~W(0);
        for(int i=0;i<5;i++){
            r&=ok[a][1<<i][x.dl[i]][k];
            c&=ok[a][1<<i][max(cl[i],cu[i]-f.excess)][k];
        }
        f.rows[a][k]=r;f.cols[a][k]=c;
    }
}
// At maximum row totals, b[i][J] is a guaranteed supply to J. For actual
// totals the guaranteed supply drops by at most du[i]-actual_row_total.
// These losses sum to excess; thus both cut bounds below are rigorous.
bool pair0(const Bounds&f,int a,int b,bool t0,int& ri,int& ci){
    int nw=t0?4:K;
    W cs[K],rs[K],ac=0,ar=0;
    for(int k=0;k<nw;k++){
        cs[k]=f.cols[b][k];rs[k]=f.rows[a][k];
        if(t0&&k==3){cs[k]&=(W(1)<<18)-1;rs[k]&=(W(1)<<18)-1;}
        ac|=cs[k];ar|=rs[k];
    }
    if(!ac||!ar)return false;
    const int masks[30]={1,2,4,8,16,30,29,27,23,15,3,5,9,17,6,10,18,12,20,24,28,26,22,14,25,21,13,19,11,7};
    for(int k=0;k<nw;k++)for(W y=rs[k];y;y&=y-1){
        int i=64*k+__builtin_ctzll(y);
        alignas(32) short g[32]={},h[32]={};
        for(int j=0;j<5;j++){
            short r=V[a][i][j];
            for(int m=0;m<32;m++)g[m]+=min(r,f.a[j][m]);
            if(f.excess)for(int m=0;m<32;m++)h[m]+=min(r,f.b[j][m]);
        }
        W test[K];copy(cs,cs+nw,test);
        bool alive=true;
        for(int m:masks){
            int t=max<int>(g[m],h[m]-f.excess);
            if(t==48)continue;
            W any=0;for(int w=0;w<nw;w++)any|=(test[w]&=ok[b][m][t][w]);
            if(!any){alive=false;break;}
        }
        if(alive)for(int w=0;w<nw;w++)if(test[w]){
            ri=i;ci=64*w+__builtin_ctzll(test[w]);return true;
        }
    }
    return false;
}
int dfs(Box x,Labs labs){
    if(((++nodes)&255)==0&&sec()>237)return -1;
    if(!tighten(x)){pruned++;return 0;}
    Bounds f;bounds(x,f);
    int ri=-1,ci=-1;
    if(pair0(f,0,0,true,ri,ci)){common++;return 0;}
    int a=0,b=0;
    for(;a<20;a++)while(labs[a]){
        b=bit(labs[a]);
        if(!pair0(f,a,b,false,ri,ci))goto branch;
        U r=compat[a][ri],c=compat[b][ci];
        for(;r;r&=r-1)labs[bit(r)]&=~c;
    }
    common++;return 0;
branch:
    int row=-1,width=0;
    for(int i=0;i<5;i++)if(x.du[i]-x.dl[i]>width){
        row=i;width=x.du[i]-x.dl[i];
    }
    if(row>=0){
        splits[0]++;
        int mid=(x.dl[row]+x.du[row]+1)/2;
        Box y=x;y.dl[row]=mid;
        int k=dfs(y,labs);if(k)return k;
        x.du[row]=mid-1;return dfs(x,labs);
    }
    int cell=-1;width=0;
    for(int j=0;j<25;j++)if(x.u[j]-x.l[j]>width){cell=j;width=x.u[j]-x.l[j];}
    if(cell>=0){
        splits[1]++;
        int mid=(x.l[cell]+x.u[cell]+1)/2;
        Box y=x;y.l[cell]=mid;
        int k=dfs(y,labs);if(k)return k;
        x.u[cell]=mid-1;return dfs(x,labs);
    }
    for(int i=0;i<5;i++)for(int j=0;j<5;j++)answer[5*i+j]=x.l[5*lab[a][i]+lab[b][j]];
    return 1;
}
long long choose(int n,int k){
    long long t=1;
    for(int i=1;i<=k;i++)t=t*(n-i+1)/i;
    return t;
}
int main(){
    init();
    for(sz=13;sz<=25;sz++){
        shapes.clear();enumerate(0,0,sz);
        long long ns=0;for(auto &s:shapes)ns+=s.weight;
        if(ns!=choose(25,sz))abort();
        nodes=common=pruned=splits[0]=splits[1]=completed=weightdone=0;
        for(auto &s:shapes){
            Box x;
            for(int i=0;i<5;i++){
                for(int j=0;j<5;j++)if(s.s[i]>>j&1)x.l[5*i+j]=1,x.u[5*i+j]=7;
                x.du[i]=7*pc(s.s[i]);
            }
            Labs all;all.fill(ALL);
            int k=dfs(x,all);
            if(k==1){printf("AVOID");for(int t:answer)printf(" %d",t);puts("");return 0;}
            if(k<0||sec()>237)break;
            completed++;weightdone+=s.weight;
        }
        printf("support %d: %s, closed shapes %lld/%zu, labelled supports %lld/%lld, nodes %lld, certificate leaves %lld, inconsistent prunes %lld, row/cell splits %lld/%lld, seconds %.3f\n",
               sz,completed==(int)shapes.size()?"CLOSED":"PARTIAL",completed,shapes.size(),
               weightdone,ns,nodes,common,pruned,splits[0],splits[1],sec());
        fflush(stdout);
        if(completed!=(int)shapes.size())break;
    }
}
'''
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as tmp:
    path=os.path.join(tmp,"deficit_boxes")
    subprocess.run([cc,"-O3","-std=c++17","-x","c++","-","-o",path],
                   input=src,text=True,check=True)
    job=subprocess.run([path],text=True,capture_output=True,check=True,timeout=251)
print(job.stdout,flush=True)

A=np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1]])
B=np.array([[(m>>j)&1 for j in range(5)] for m in range(32)])
def comp(n,d):
    if d==1:
        yield (n,)
    else:
        for i in range(n+1):
            for z in comp(n-i,d-1):
                yield (i,)+z
@lru_cache(None)
def margins(q):
    v=[]
    for t in range(q):
        b=np.array([(-t)%q,t,t,t,(-2*t)%q])
        for z in comp((6*q-int(b.sum()))//q,5):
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
    if p[:1]==["support"]:
        s=int(p[1][:-1])
        w=int(p[p.index("supports")+1].split("/")[0])
        poly=[1]
        for _ in range(s):
            new=[0]*(len(poly)+7)
            for i,a in enumerate(poly):
                for j in range(1,8):
                    new[i+j]+=a
            poly=new
        print("support",s,"exact certified labelled matrices from completed shapes",w*poly[81])
    if p[:1]==["AVOID"]:
        h=np.array(list(map(int,p[1:]))).reshape(5,5)
        assert h.sum()==81 and np.all((0<=h)&(h<=7)) and check(h,8)==(0,None)
        print("independent exact N48=0: h =",h.tolist(),flush=True)
        for i in range(25):
            M=2*h+1
            M.flat[i]-=1
            assert M.sum()==186 and M.max()<=15
            n,w=check(M,16)
            print("omit",divmod(i,5),"feasible margin pairs",n,
                  "profile and indexed contribution" if n else "exact N96",
                  w if n else 0,flush=True)
```
