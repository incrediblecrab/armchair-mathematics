```python
import os
import shutil
import subprocess
import tempfile
import itertools
import math
from functools import lru_cache

import numpy as np

# Branch on a maximum-violation Hall cut, choosing one of minimum cardinality.
# This gives TEN additional strip inequalities, not just the rectangle bound:
# inside I, h(i,J)<R[i]; outside I, h(i,J)>=R[i], and similarly for columns.
# These branches need not be disjoint; we never assume earlier cuts hold.
# Grade the full unrestricted problem by the number of zero entries. Unlike
# a uniform lower bound, a zero budget can be propagated into disjoint regions.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
using P=array<int,5>;
using S=short;
using T=array<S,1024>;
struct Box{T l{},u{};};
struct Cut{short z,t;};
struct Info{bool built=false,bad=false;vector<Cut> cuts;};
struct Cl{P f;vector<int> valid;};
vector<P> V;
vector<array<short,32>> sums;
vector<Info> memo;
vector<Cl> cls;
vector<pair<int,int>> tasks;
vector<int> rr,cc;
int ar[1024],pop[32],nm,H,Z,nodes,budget,ans[25];
long long visits,common,contr,striprejected;
Box base;
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
double deadline;
int id(int i,int j){return 32*i+j;}
void mk(P f,int pos){
    if(pos<5){
        for(int i=0;i<=5*H/8;i++){
            if((pos==2||pos==3)&&i>f[pos-1])continue;
            f[pos]=i;mk(f,pos+1);
        }
        return;
    }
    int l=0,u=0;
    for(int t:f)l+=max(5,8*t),u+=min(5*H,8*t+7);
    if(l>81||u<81)return;
    Cl c{f,{}};
    for(int r=0;r<nm;r++){
        bool ok=true;for(int j=0;j<5;j++)if(V[r][j]>min(5*H,8*f[j]+7))ok=false;
        if(ok)c.valid.push_back(r);
    }
    cls.push_back(move(c));
}
void init(int high,int zeros){
    H=high;Z=zeros;V.clear();sums.clear();memo.clear();cls.clear();tasks.clear();
    for(int t=0;t<8;t++)for(int a=(8-t)%8;a<=5*H;a+=8)
    for(int b=t;b<=5*H;b+=8)for(int c=t;c<=5*H;c+=8)for(int d=t;d<=5*H;d+=8){
        int e=48-a-b-c-d;
        if(e>=0&&e<=5*H&&e%8==(16-2*t)%8)V.push_back({a,b,c,d,e});
    }
    nm=V.size();memo.resize(nm*nm);
    for(P v:V){
        array<short,32>s{};
        for(int i=1;i<32;i++)s[i]=s[i&(i-1)]+v[__builtin_ctz(unsigned(i))];
        sums.push_back(s);
    }
    for(int i=0;i<32;i++)pop[i]=__builtin_popcount(unsigned(i));
    for(int i=1;i<32;i++)for(int j=1;j<32;j++){
        int z=id(i,j),a=ar[z]=pop[i]*pop[j];
        base.l[z]=max({0,a-Z,81-H*(25-a)});
        base.u[z]=min(H*a,81-max(0,25-a-Z));
        if(pop[i]>=4&&pop[j]>=4&&a<25)base.u[z]=min<int>(base.u[z],a==16?73:76);
    }
    mk(P{},0);
    for(int i=0;i<(int)cls.size();i++)for(int j=0;j<=i;j++)tasks.push_back({i,j});
}
Info &get(int r,int c){
    auto &p=memo[r*nm+c];
    if(p.built)return p;
    p.built=true;
    for(int i=1;i<32;i++)for(int j=1;j<32;j++){
        int z=id(i,j),t=sums[r][i]+sums[c][j]-48;
        if(t<=base.l[z])continue;
        if(t>base.u[z]){p.bad=true;p.cuts.clear();return p;}
        bool ok=true;
        for(int k=0;k<5;k++){
            int a=id(1<<k,j),b=id(i,1<<k);
            if((i>>k&1)?V[r][k]<=base.l[a]:V[r][k]>base.u[a])ok=false;
            if((j>>k&1)?V[c][k]<=base.l[b]:V[c][k]>base.u[b])ok=false;
        }
        if(ok)p.cuts.push_back({(S)z,(S)t});
    }
    return p;
}
inline bool rel(Box &x,int a,int b,int c){
    x.l[c]=max<int>(x.l[c],x.l[a]+x.l[b]);x.u[c]=min<int>(x.u[c],x.u[a]+x.u[b]);
    if(x.l[c]>x.u[c])return false;
    x.l[a]=max<int>(x.l[a],x.l[c]-x.u[b]);x.u[a]=min<int>(x.u[a],x.u[c]-x.l[b]);
    if(x.l[a]>x.u[a])return false;
    x.l[b]=max<int>(x.l[b],x.l[c]-x.u[a]);x.u[b]=min<int>(x.u[b],x.u[c]-x.l[a]);
    return x.l[b]<=x.u[b];
}
bool prop(Box &x){
    for(int pass=0;pass<2;pass++){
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
        if(Z>0&&Z<25){
            T must{};
            for(int i=1;i<32;i++)for(int j=1;j<32;j++){
                int z=id(i,j),p=i&(i-1),q=j&(j-1);
                must[z]=max({0,ar[z]-x.u[z],must[id(p,j)]+must[id(i^p,j)],
                             must[id(i,q)]+must[id(i,j^q)]});
            }
            if(must[1023]>Z)return false;
            for(int i=1;i<32;i++)for(int j=1;j<32;j++){
                int z=id(i,j),p=31^i,q=31^j;
                int outside=max(must[id(p,31)]+must[id(i,q)],must[id(31,q)]+must[id(p,j)]);
                x.l[z]=max<int>(x.l[z],ar[z]-Z+outside);
                if(x.l[z]>x.u[z])return false;
            }
        }
    }
    return true;
}
bool possible(const Box&x,int r,int c,Cut e){
    int i=e.z/32,j=e.z%32,ui=0,uj=0,oi=0,oj=0;
    for(int k=0;k<5;k++){
        int a=id(1<<k,j),b=id(i,1<<k),v=V[r][k],w=V[c][k];
        if(i>>k&1){
            if(x.l[a]>=v)return false;
            ui+=min<int>(x.u[a],v-1);
        }else{
            if(x.u[a]<v)return false;
            oi+=max<int>(x.l[a],v);
        }
        if(j>>k&1){
            if(x.l[b]>=w)return false;
            uj+=min<int>(x.u[b],w-1);
        }else{
            if(x.u[b]<w)return false;
            oj+=max<int>(x.l[b],w);
        }
    }
    int ub=min({ui,uj,e.t-1});
    return ub>=x.l[e.z]&&oi<=x.u[id(31^i,j)]&&oj<=x.u[id(i,31^j)]
        &&x.l[id(31,j)]-x.u[id(31^i,j)]<=ub&&x.l[id(i,31)]-x.u[id(i,31^j)]<=ub
        &&x.l[e.z]+oi<=x.u[id(31,j)]&&x.l[e.z]+oj<=x.u[id(i,31)];
}
void condition(Box&x,int r,int c,Cut e){
    int i=e.z/32,j=e.z%32;
    x.u[e.z]=min<int>(x.u[e.z],e.t-1);
    for(int k=0;k<5;k++){
        int a=id(1<<k,j),b=id(i,1<<k),v=V[r][k],w=V[c][k];
        if(i>>k&1)x.u[a]=min<int>(x.u[a],v-1);else x.l[a]=max<int>(x.l[a],v);
        if(j>>k&1)x.u[b]=min<int>(x.u[b],w-1);else x.l[b]=max<int>(x.l[b],w);
    }
}
vector<int> rankm(const Box &x,const vector<int>& ids,bool row){
    int l[5],u[5],mid[5],s=0;
    for(int j=0;j<5;j++){
        int z=row?id(1<<j,31):id(31,1<<j);
        l[j]=x.l[z];u[j]=x.u[z];s+=(mid[j]=l[j]+u[j]);
    }
    vector<pair<int,int>> ps;
    for(int r:ids){
        int cost=0;bool ok=true;
        for(int j=0;j<5;j++){
            int v=V[r][j];if(v>u[j]){ok=false;break;}
            cost+=abs(s*v-48*mid[j])+5*s*max(0,v-l[j]);
        }
        if(ok)ps.push_back({cost,r});
    }
    sort(ps.begin(),ps.end());
    vector<int> out;for(auto p:ps)out.push_back(p.second);return out;
}
int dfs(Box &x){
    if(++nodes>budget)return -1;
    if(((++visits)&255)==0&&sec()>deadline)return -1;
    if(!prop(x)){contr++;return 0;}
    auto rv=rankm(x,rr,true),cv=rankm(x,cc,false);
    int nr=rv.size(),nc=cv.size(),br=-1,bc=-1;
    vector<Cut> best,opts;
    for(int rad=0;rad<max(nr,nc);rad++){
        for(int a=0;a<=rad&&a<nr;a++)for(int b=a==rad?0:rad;b<=rad&&b<nc;b++){
            int r=rv[a],c=cv[b];auto &p=get(r,c);
            if(p.bad)continue;
            bool blocked=false;
            for(auto e:p.cuts)if(x.u[e.z]<e.t){blocked=true;break;}
            if(blocked)continue;
            opts.clear();
            for(auto e:p.cuts)if(x.l[e.z]<e.t){
                if(possible(x,r,c,e))opts.push_back(e);else striprejected++;
                if(br>=0&&opts.size()>=best.size())break;
            }
            if(opts.empty()){common++;return 0;}
            if(br<0||opts.size()<best.size()){br=r;bc=c;best=opts;}
        }
        if(br>=0&&rad>=(best.size()<=2?3:6))break;
    }
    if(br>=0){
        for(auto e:best){
            Box y=x;condition(y,br,bc,e);
            int k=dfs(y);if(k)return k;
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
        int k=dfs(y);if(k)return k;x.l[q]=mid+1;return dfs(x);
    }
    for(int i=0;i<5;i++)for(int j=0;j<5;j++)ans[5*i+j]=x.l[id(1<<i,1<<j)];
    if(count(ans,ans+25,0)>Z)return 0;
    for(int i=1;i<32;i++)for(int j=1;j<32;j++){
        int n=0;for(int a=0;a<5;a++)if(i>>a&1)for(int b=0;b<5;b++)if(j>>b&1)n+=ans[5*a+b];
        if(n<x.l[id(i,j)]||n>x.u[id(i,j)])return 0;
    }
    return 1;
}
int main(){
    struct Run{int h,z;double secs;};
    for(auto g:vector<Run>{{7,0,20},{5,25,22},{7,1,35},{6,25,50},{7,2,48},{7,25,53}}){
        double t0=sec();init(g.h,g.z);deadline=t0+g.secs;
        vector<int> todo(tasks.size());iota(todo.begin(),todo.end(),0);
        visits=common=contr=striprejected=0;
        for(int lim:{4,32,256,4096,1000000000}){
            budget=lim;vector<int> left;
            for(int k:todo){
                if(sec()>=deadline){left.push_back(k);continue;}
                auto [a,b]=tasks[k];Box x=base;
                for(int i=0;i<5;i++){
                    int p=id(1<<i,31),q=id(31,1<<i),f=cls[a].f[i],g=cls[b].f[i];
                    x.l[p]=max<int>(x.l[p],max(5,8*f));x.u[p]=min<int>(x.u[p],8*f+7);
                    x.l[q]=max<int>(x.l[q],max(5,8*g));x.u[q]=min<int>(x.u[q],8*g+7);
                }
                rr=cls[a].valid;cc=cls[b].valid;nodes=0;
                int u=dfs(x);
                if(u==1){printf("AVOID");for(int a:ans)printf(" %d",a);puts("");return 0;}
                if(u<0)left.push_back(k);
            }
            todo.swap(left);
            if(todo.empty()||sec()>=deadline)break;
        }
        printf("DOMAIN %d %d %s %zu/%zu floor boxes closed; %lld nodes; %lld common pairs; %lld infeasible; %lld putative cuts rejected by maximum-cut strips; %.3fs\n",
               H,Z,todo.empty()?"CLOSED":"PARTIAL",tasks.size()-todo.size(),tasks.size(),
               visits,common,contr,striprejected,sec()-t0);fflush(stdout);
    }
}
'''
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as tmp:
    path=os.path.join(tmp,"maxcuts")
    subprocess.run([cc,"-O3","-march=native","-std=c++17","-x","c++","-","-o",path],
                   input=src,text=True,check=True)
    job=subprocess.run([path],text=True,capture_output=True,check=True,timeout=247)
print(job.stdout,flush=True)
for line in job.stdout.splitlines():
    p=line.split()
    if p[:1]==["DOMAIN"] and p[3]=="CLOSED":
        H,Z=map(int,p[1:3])
        dp={(0,0):1}
        for _ in range(25):
            nd={}
            for (s,z),w in dp.items():
                for a in range(min(H,81-s)+1):
                    k=s+a,z+(a==0)
                    if k[1]<=Z:
                        nd[k]=nd.get(k,0)+w
            dp=nd
        print("labelled population certified for cap",H,"zero budget",Z,":",
              sum(w for (s,z),w in dp.items() if s==81))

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
def pairs(h,q):
    v,s=margins(q)
    ci=np.flatnonzero(np.all(v<=h.sum(0),axis=1))
    hj=h@B.T
    out=[]
    for i in np.flatnonzero(np.all(v<=h.sum(1),axis=1)):
        ub=np.minimum(v[i,:,None],hj).sum(0)
        out.extend((tuple(map(int,v[i])),tuple(map(int,v[j])))
                   for j in ci[np.all(s[ci]<=ub,axis=1)])
    return out

# Independently compute the FULL indexed coefficient, not just one profile,
# for the unrestricted search's four-margin-pair near miss.
def coefficient(h,R,C):
    order=sorted(range(5),key=lambda i:math.prod(min(R[i],C[j],int(h[i,j]))+1 for j in range(5)))
    @lru_cache(None)
    def rec(k,c):
        if k==5:
            return int(not any(c))
        i=order[k]
        ways=0
        def row(j,left,res,w):
            nonlocal ways
            if j==5:
                if not left:
                    ways+=w*rec(k+1,tuple(res))
                return
            u=min(left,c[j],int(h[i,j]))
            l=max(0,left-sum(min(c[t],int(h[i,t])) for t in range(j+1,5)))
            for x in range(l,u+1):
                row(j+1,left-x,res+[c[j]-x],w*math.comb(int(h[i,j]),x))
        row(0,R[i],[],1)
        return ways
    return rec(0,C)
hard=np.array([[7,7,0,2,7],[0,1,0,7,7],[0,0,0,0,0],[1,0,0,7,7],[7,7,0,7,7]])
ps=pairs(hard,8)
assert len(ps)==4 and hard.sum()==81
terms=[(r,c,coefficient(hard,r,c)) for r,c in ps]
print("four-pair h: exact indexed counts partitioned by margins",terms)
print("four-pair h: full N48 =",sum(w for _,_,w in terms))
for line in job.stdout.splitlines():
    if line.startswith("AVOID "):
        h=np.array(list(map(int,line.split()[1:]))).reshape(5,5)
        assert h.sum()==81 and np.all((0<=h)&(h<=7)) and not pairs(h,8)
        print("independent exact N48=0: h =",h.tolist(),flush=True)
        for k in range(25):
            M=2*h+1
            M.flat[k]-=1
            assert M.sum()==186 and M.max()<=15
            p=pairs(M,16)
            if not p:
                print("omit",divmod(k,5),"M",M.tolist(),"exact N96=0",flush=True)
            else:
                import networkx as nx
                r,c=p[0]
                G=nx.DiGraph()
                for i in range(5):
                    G.add_edge(10,i,capacity=r[i])
                    G.add_edge(5+i,11,capacity=c[i])
                    for j in range(5):
                        G.add_edge(i,5+j,capacity=int(M[i,j]))
                f,flow=nx.maximum_flow(G,10,11)
                x=np.array([[flow[i][5+j] for j in range(5)] for i in range(5)])
                assert f==x.sum()==96 and np.all((0<=x)&(x<=M))
                assert not np.any((x.sum(0)@A)%16) and not np.any((x.sum(1)@A)%16)
                print("omit",divmod(k,5),"feasible pairs",len(p),"profile",x.tolist(),
                      "indexed contribution",math.prod(math.comb(int(a),int(b)) for a,b in zip(M.flat,x.flat)),flush=True)
```
