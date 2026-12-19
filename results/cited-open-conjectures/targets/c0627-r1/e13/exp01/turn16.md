```python
import base64
import itertools
import math
import os
import shutil
import subprocess
import tempfile
import zlib

import networkx as nx
import numpy as np

encoded = r"""c-rk&v2KGf5Iq|Ud0=qbg{li860;?Su2kyK&p=Vc+)p?%6{$nJ<#QN1WXLCU=%*Ar;E*OLL<%8l{T2@HV*Jj$mjkdE97z-KI!xRHRRKV*gUPY=D5iRqXpw*y@hY5W+bnNag3!0`IiW=Q)hj?0_h+W(lWi=>X}_J%T+<!!);pW;Lb21JX=h!~YJL)Bux2JzdcDc@=knCQ^fm^UT4DSdfq!}@)iW&B1)slQsYQ8XQchf{R;hqpZu{r?5;^2r{2$9)#!7W_@fd*XC?eqtO|wN6tYB+>r4hRr_4F7Gr1p#H17ylh(fh9UkGP@r20mA3B#|65xAvJ4;QDq|ax92yvExfJ62-9jf8b@=ve>k~B6!D*cM>-&(}bBr!{V+cPGvf_rD4Z&X*R}~bt{Xj05)boMesZ4?2V2C!VE*i7u_T5b&o5-%r#c_x|eMT3Ovz(jiJ!}&S>W&yUr&L%%vN*yox6E9OG&DUo>ba%K;W|eRTvZEG#T6E{-3D#4$q"""
flags = np.unpackbits(np.frombuffer(zlib.decompress(base64.b85decode(encoded)), np.uint8),
                      bitorder="little")[:42778]
side = [f for f in itertools.product(range(5), repeat=5)
        if f[1]>=f[2]>=f[3] and sum(max(5,8*k) for k in f)<=81<=sum(min(35,8*k+7) for k in f)]
tasks = [(a*(a+1)//2+b, r+side[b]) for a,r in enumerate(side) for b in range(a+1)
         if flags[a*(a+1)//2+b]]
assert len(side)==292 and len(tasks)==404

# Maximizing cuts from different margin pairs must be mutually consistent:
# if z maximizes t_p(z)-h(z), then h(w)-h(z)>=t_p(w)-t_p(z),
# strictly if w precedes z in the canonical tie order. Track these as a
# difference-constraint system on the active rectangles. Positive cycles
# reject candidate branches BEFORE branching. For two overlapping rectangles,
# cancel their intersection before bounding their difference.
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
constexpr int N=1024,MAXD=13;
struct Box{alignas(64) S l[N]{},u[N]{};};
struct Margin{P v;alignas(64) S s[32]{};};
struct Cut{S z,t;};
struct Info{bool built=false,bad=false;vector<Cut> cs;};
struct Active{int r,c,z,t;};
struct Cross{S a,b; signed char k,l,rev,eps;};
struct Score{int s,r,c;bool operator<(const Score&o)const{
    if(s!=o.s)return s<o.s;if(r!=o.r)return r<o.r;return c<o.c;
}};
vector<Cross> cross0[N];
vector<Margin> v;
vector<Info> memo;
vector<Active> hist;
vector<array<int,3>> parts;
vector<int> rs,cs;
int sz[32],priority0[N],nm,local,budget,answer[25];
Box base;
long long visits=0,wins=0,emptyb=0,cyc=0,dcempty=0;
auto beginT=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-beginT).count();}
double stop;
int id(int i,int j){return 32*i+j;}
int demand(int r,int c,int z){return v[r].s[z/32]+v[c].s[z%32]-48;}
int eps(int z,int w){return priority0[w]<priority0[z];}
void init(){
    for(int t=0;t<8;t++)for(int a=(8-t)%8;a<=35;a+=8)
    for(int b=t;b<=35;b+=8)for(int c=t;c<=35;c+=8)for(int d=t;d<=35;d+=8){
        int e=48-a-b-c-d;
        if(e<0||e>35||e%8!=(16-2*t)%8)continue;
        Margin m{{a,b,c,d,e}};
        for(int i=1;i<32;i++)m.s[i]=m.s[i&(i-1)]+m.v[__builtin_ctz(unsigned(i))];
        v.push_back(m);
    }
    nm=v.size();memo.resize(nm*nm);
    for(int i=0;i<32;i++)sz[i]=__builtin_popcount(unsigned(i));
    for(int i=0;i<32;i++)for(int j=0;j<32;j++)
        priority0[id(i,j)]=1024*(sz[i]+sz[j])+id(i,j);
    for(int i=1;i<32;i++){
        for(int a=(i-1)&i;a;a=(a-1)&i)if(a<(a^i))parts.push_back({a,a^i,i});
        for(int j=1;j<32;j++){
            int z=id(i,j),ar=sz[i]*sz[j];
            base.l[z]=max(0,81-7*(25-ar));base.u[z]=min(81,7*ar);
            if(sz[i]>=4&&sz[j]>=4&&ar<25)base.u[z]=min<int>(base.u[z],ar==16?73:76);
            for(int rev=0;rev<2;rev++){
                int ii=rev?j:i,jj=rev?i:j;
                for(int k=ii;;k=(k-1)&ii){
                    for(int l=31^jj;;l=(l-1)&(31^jj)){
                        if(k||l){
                            int ni=ii^k,nj=jj|l,nz=rev?id(nj,ni):id(ni,nj);
                            cross0[z].push_back({(S)(rev?id(l,ni):id(ni,l)),
                                (S)(rev?id(jj,k):id(k,jj)),(signed char)k,(signed char)l,
                                (signed char)rev,(signed char)eps(z,nz)});
                        }
                        if(!l)break;
                    }
                    if(!k)break;
                }
            }
            stable_sort(cross0[z].begin(),cross0[z].end(),[](Cross a,Cross b){
                return sz[a.k]+sz[a.l]<sz[b.k]+sz[b.l];
            });
        }
    }
}
Info& info(int r,int c){
    auto &p=memo[r*nm+c];if(p.built)return p;p.built=true;
    for(int i=1;i<32;i++)for(int j=1;j<32;j++){
        int z=id(i,j),t=demand(r,c,z);
        if(t<=base.l[z])continue;
        if(t>base.u[z]){p.bad=true;p.cs.clear();return p;}
        bool good=true;
        for(int k=0;k<5;k++){
            if((i>>k&1)?!v[r].v[k]:v[r].v[k]>7*sz[j])good=false;
            if((j>>k&1)?!v[c].v[k]:v[c].v[k]>7*sz[i])good=false;
        }
        if(good)p.cs.push_back({(S)z,(S)t});
    }
    return p;
}
int delta(Cross e,int r,int c){
    return (e.rev?v[r].s[e.l]-v[c].s[e.k]:v[c].s[e.l]-v[r].s[e.k])+e.eps;
}
bool enforce(Box& x,Active a){
    int ub=a.t-x.l[a.z],lb=1;
    if(ub<1)return false;
    for(int i=1;i<32;i++){
        int off=v[a.r].s[i]-48;
        for(int j=1;j<32;j++){
            int w=id(i,j),t=off+v[a.c].s[j]+eps(a.z,w);
            x.l[w]=max<int>(x.l[w],t-ub);
            lb=max(lb,t-x.u[w]);
        }
    }
    if(lb>ub)return false;
    x.u[a.z]=min<int>(x.u[a.z],a.t-lb);
    for(auto e:cross0[a.z]){
        int d=delta(e,a.r,a.c);
        if(x.u[e.a]-x.l[e.b]<d)return false;
        x.l[e.a]=max<int>(x.l[e.a],x.l[e.b]+d);
        x.u[e.b]=min<int>(x.u[e.b],x.u[e.a]-d);
    }
    return true;
}
bool rowsweep(Box&x){
    for(auto [a0,b0,c0]:parts){
        int a=32*a0,b=32*b0,c=32*c0;
        int bad=0;
        for(int j=0;j<32;j++){
            S l=max<int>(x.l[c+j],x.l[a+j]+x.l[b+j]),u=min<int>(x.u[c+j],x.u[a+j]+x.u[b+j]);
            S al=max<int>(x.l[a+j],l-x.u[b+j]),au=min<int>(x.u[a+j],u-x.l[b+j]);
            S bl=max<int>(x.l[b+j],l-au),bu=min<int>(x.u[b+j],u-al);
            bad|=int(l>u)|int(al>au)|int(bl>bu);
            x.l[c+j]=l;x.u[c+j]=u;x.l[a+j]=al;x.u[a+j]=au;x.l[b+j]=bl;x.u[b+j]=bu;
        }
        if(bad)return false;
    }
    for(int m=1;m<32;m++)for(int k=1;k<3;k++)if((m&(3<<k))==(2<<k)){
        int a=id(m^(3<<k),31),b=id(m,31);
        x.l[a]=max(x.l[a],x.l[b]);x.u[b]=min(x.u[b],x.u[a]);
        if(x.l[a]>x.u[a]||x.l[b]>x.u[b])return false;
    }
    return true;
}
void tr(const Box&x,Box&y){
    for(int i=0;i<32;i+=8)for(int j=0;j<32;j+=8)
        for(int a=i;a<i+8;a++)for(int b=j;b<j+8;b++){
            y.l[id(b,a)]=x.l[id(a,b)];y.u[id(b,a)]=x.u[id(a,b)];
        }
}
bool prop(Box &x,bool root){
    Box y;
    for(int pass=0;pass<(root?3:2);pass++){
        if(!hist.empty()&&!enforce(x,hist.back()))return false;
        if(!rowsweep(x))return false;
        tr(x,y);if(!rowsweep(y))return false;tr(y,x);
        for(int i=1;i<31;i++)for(int j=1;j<31;j++){
            int z=id(i,j),w=id(31^i,31^j),a=id(i,31),b=id(31,j);
            x.l[z]=max<int>(x.l[z],x.l[w]+x.l[a]+x.l[b]-81);
            x.u[z]=min<int>(x.u[z],x.u[w]+x.u[a]+x.u[b]-81);
            if(x.l[z]>x.u[z])return false;
        }
    }
    return true;
}
// Lower bound on h(w)-h(z) from the two possible strip decompositions
// of each difference set. The shared intersection cancels identically.
int geom(const Box&x,int z,int w){
    int i=z/32,j=z%32,k=w/32,l=w%32,a=i&k,b=j&l;
    int pos=max(x.l[id(k^a,l)]+x.l[id(a,l^b)],x.l[id(k,l^b)]+x.l[id(k^a,b)]);
    int neg=min(x.u[id(i^a,j)]+x.u[id(a,j^b)],x.u[id(i,j^b)]+x.u[id(i^a,b)]);
    return max(pos-neg,int(x.l[w])-x.u[z]);
}
struct DB{
    int n,z[MAXD],dist[MAXD][MAXD];
    Active old[MAXD];
    bool build(Box&x){
        n=1+min<int>(MAXD-1,hist.size());z[0]=0;
        for(int i=1;i<n;i++){old[i]=hist[hist.size()-i];z[i]=old[i].z;}
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            int d=geom(x,z[i],z[j]);
            if(i&&j)d=max(d,demand(old[i].r,old[i].c,z[j])-old[i].t+eps(z[i],z[j]));
            dist[i][j]=d;
        }
        for(int k=0;k<n;k++){
            if(dist[k][k]>0)return false;
            for(int i=0;i<n;i++)for(int j=0;j<n;j++)
                dist[i][j]=max(dist[i][j],dist[i][k]+dist[k][j]);
            for(int i=0;i<n;i++)if(dist[i][i]>0)return false;
        }
        for(int i=1;i<n;i++){
            int w=z[i];x.l[w]=max<int>(x.l[w],dist[0][i]);x.u[w]=min<int>(x.u[w],-dist[i][0]);
            if(x.l[w]>x.u[w])return false;
        }
        return true;
    }
    bool possible(const Box&x,int r,int c,Cut q)const{
        int in[MAXD],out[MAXD];in[0]=x.l[q.z];out[0]=-min<int>(x.u[q.z],q.t-1);
        for(int i=1;i<n;i++){
            int w=z[i],d=demand(old[i].r,old[i].c,q.z)-old[i].t+eps(w,q.z);
            int e=demand(r,c,w)-q.t+eps(q.z,w);
            if(d+e>0)return false;
            in[i]=max(d,geom(x,w,q.z));out[i]=max(e,geom(x,q.z,w));
            if(in[i]+out[i]>0)return false;
        }
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)
            if(out[i]+dist[i][j]+in[j]>0)return false;
        return true;
    }
};
vector<int> rankm(const Box&x,const vector<int>&ids,bool row){
    int l[5],u[5],m[5],s=0;
    for(int i=0;i<5;i++){
        int z=row?id(1<<i,31):id(31,1<<i);
        l[i]=x.l[z];u[i]=x.u[z];s+=(m[i]=l[i]+u[i]);
    }
    vector<pair<int,int>> scored;
    for(int r:ids){
        int cost=0;bool ok=true;
        for(int i=0;i<5;i++){
            int w=v[r].v[i];if(w>u[i]){ok=false;break;}
            cost+=abs(s*w-48*m[i])+4*s*max(0,w-l[i]);
        }
        if(ok)scored.push_back({cost,r});
    }
    sort(scored.begin(),scored.end());vector<int> ret;
    for(auto p:scored)ret.push_back(p.second);return ret;
}
int dfs(Box &x,bool root){
    if(++local>budget)return -1;
    if(((++visits)&255)==0&&sec()>stop)return -1;
    if(!prop(x,root)){emptyb++;return 0;}
    DB db;if(!db.build(x)){dcempty++;return 0;}
    auto rv=rankm(x,rs,true),cv=rankm(x,cs,false);
    int nr=rv.size(),nc=cv.size(),br=-1,bc=-1,qbest=1000000000;
    vector<Cut> best,opts;
    for(int pass=0;pass<2&&br<0;pass++){
        int lim=pass?nr:min(nr,root?24:14);
        vector<Score> pool;
        for(int a=0;a<lim;a++){
            int r=rv[a];alignas(64) S d[32],e[32];
            fill(d,d+32,-120);fill(e,e+32,-120);
            for(int i=1;i<32;i++)for(int j=0;j<32;j++){
                d[j]=max<int>(d[j],v[r].s[i]-x.l[id(i,j)]);
                e[j]=max<int>(e[j],v[r].s[i]-x.u[id(i,j)]);
            }
            d[0]=e[0]=-120;
            for(int b=0;b<nc;b++){
                int c=cv[b];S h=-120,l=-120;
                for(int j=0;j<32;j++){h=max<S>(h,d[j]+v[c].s[j]);l=max<S>(l,e[j]+v[c].s[j]);}
                if(l>48)continue;
                if(h<=48){wins++;return 0;}
                pool.push_back({(h-48)*256+min(255,a+b),r,c});
            }
        }
        if(!pass&&pool.size()>28){nth_element(pool.begin(),pool.begin()+28,pool.end());pool.resize(28);}
        sort(pool.begin(),pool.end());
        for(auto g:pool){
            int r=g.r,c=g.c;auto&p=info(r,c);if(p.bad)continue;
            opts.clear();int loss=0;bool abandon=false;
            for(auto q:p.cs)if(x.l[q.z]<q.t){
                bool ok=true;
                for(auto e:cross0[q.z])if(x.u[e.a]-x.l[e.b]<delta(e,r,c)){ok=false;break;}
                if(!ok)continue;
                if(!db.possible(x,r,c,q)){cyc++;continue;}
                opts.push_back(q);loss+=min(16,q.t-x.l[q.z]);
                if(32*(int)opts.size()+loss>=qbest){abandon=true;break;}
            }
            if(abandon)continue;
            if(opts.empty()){wins++;return 0;}
            br=r;bc=c;best=opts;qbest=32*opts.size()+loss;
            if(pass)break;
        }
    }
    if(br>=0){
        for(auto q:best){
            Box y=x;y.u[q.z]=min<S>(y.u[q.z],q.t-1);
            hist.push_back({br,bc,q.z,q.t});
            int k=dfs(y,false);hist.pop_back();if(k)return k;
        }
        return 0;
    }
    int z=-1;
    for(int i=0;i<5;i++)for(int j=0;j<5;j++){
        int k=id(1<<i,1<<j);
        if(x.l[k]<x.u[k]&&(z<0||x.u[k]-x.l[k]>x.u[z]-x.l[z]))z=k;
    }
    if(z>=0){
        int mid=(x.l[z]+x.u[z])/2;Box y=x;y.u[z]=mid;
        int k=dfs(y,false);if(k)return k;x.l[z]=mid+1;return dfs(x,false);
    }
    for(int i=0;i<5;i++)for(int j=0;j<5;j++)answer[5*i+j]=x.l[id(1<<i,1<<j)];
    for(int i=1;i<32;i++)for(int j=1;j<32;j++){
        int s=0;for(int a=0;a<5;a++)if(i>>a&1)for(int b=0;b<5;b++)if(j>>b&1)s+=answer[5*a+b];
        if(s<x.l[id(i,j)]||s>x.u[id(i,j)])return 0;
    }
    return 1;
}
int run(array<int,10> t){
    Box x=base;rs.clear();cs.clear();local=0;
    for(int i=0;i<5;i++)for(int k=0;k<2;k++){
        int z=k?id(31,1<<i):id(1<<i,31),f=t[5*k+i];
        x.l[z]=max(5,8*f);x.u[z]=min(35,8*f+7);
    }
    for(int r=0;r<nm;r++){
        bool a=true,b=true;
        for(int i=0;i<5;i++){
            a&=v[r].v[i]<=x.u[id(1<<i,31)];
            b&=v[r].v[i]<=x.u[id(31,1<<i)];
        }
        if(a)rs.push_back(r);if(b)cs.push_back(r);
    }
    return dfs(x,true);
}
int main(){
    init();array<int,10> t;vector<array<int,10>> tasks;
    while(cin>>t[0]){for(int j=1;j<10;j++)cin>>t[j];tasks.push_back(t);}
    vector<int> todo(tasks.size());iota(todo.begin(),todo.end(),0);
    stop=sec()+238;
    for(int lim:{6500,30000,200000,1000000000}){
        budget=lim;vector<int> left;
        for(int i:todo){
            if(sec()>=stop){left.push_back(i);continue;}
            int k=run(tasks[i]);
            if(k==1){printf("AVOID");for(int a:answer)printf(" %d",a);puts("");return 0;}
            if(k<0)left.push_back(i);
        }
        todo.swap(left);
        printf("allowance %d: open %zu/%zu, visits %lld, universal pair %lld, infeasible %lld, difference-cycle domains %lld, cut alternatives rejected by difference closure %lld, %.2fs\n",
               lim,todo.size(),tasks.size(),visits,wins,emptyb,dcempty,cyc,sec());fflush(stdout);
        if(todo.empty()||sec()>=stop)break;
    }
    printf("OPEN");for(int i:todo)printf(" %d",i);puts("");
}
'''
with tempfile.TemporaryDirectory() as tmp:
    path=os.path.join(tmp,"difference")
    cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-O3","-march=native","-std=c++17","-x","c++","-","-o",path],
                   input=src,text=True,check=True)
    job=subprocess.run([path],input="\n".join(" ".join(map(str,t)) for _,t in tasks),
                       capture_output=True,text=True,check=True,timeout=255)

A=np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1]])
B=np.array([[(m>>j)&1 for j in range(5)] for m in range(32)])
def verify(h,q):
    vv=[]
    for t in range(q):
        b=((-t)%q,t,t,t,(-2*t)%q)
        k=(6*q-sum(b))//q
        for z in itertools.combinations(range(k+4),4):
            w=(-1,)+z+(k+4,)
            vv.append([b[i]+q*(w[i+1]-w[i]-1) for i in range(5)])
    v=np.array(vv)
    assert np.all(v.sum(1)==6*q) and not np.any((v@A)%q)
    ci=np.flatnonzero(np.all(v<=h.sum(0),axis=1));sub=v[ci]@B.T
    hj=h@B.T
    for r in v[np.all(v<=h.sum(1),axis=1)]:
        jj=ci[np.all(sub<=np.minimum(r[:,None],hj).sum(axis=0),axis=1)]
        if len(jj):
            c=v[jj[0]];g=nx.DiGraph()
            for i in range(5):
                g.add_edge(10,i,capacity=int(r[i]));g.add_edge(i+5,11,capacity=int(c[i]))
                for j in range(5):g.add_edge(i,j+5,capacity=int(h[i,j]))
            f,d=nx.maximum_flow(g,10,11)
            x=np.array([[d[i][j+5] for j in range(5)] for i in range(5)])
            assert f==x.sum()==6*q and np.all((0<=x)&(x<=h))
            assert not np.any((x.sum(0)@A)%q) and not np.any((x.sum(1)@A)%q)
            return x.tolist(),math.prod(math.comb(int(m),int(k)) for m,k in zip(h.flat,x.flat))
    return None

for line in job.stdout.splitlines():
    p=line.split()
    if p[:1]==["OPEN"]:
        left=[tasks[int(i)] for i in p[1:]]
        shapes={tuple(sorted((tuple(sorted(t[:5])),tuple(sorted(t[5:]))))) for _,t in left}
        print("unrestricted search: open labelled boxes",len(left),"/42778; open physical classes",len(shapes),"/780")
        print("remaining triangular indices:",*[i for i,_ in left])
        from collections import Counter
        print("open physical classes by frequency:",Counter(tuple(sorted((tuple(sorted(t[:5])),tuple(sorted(t[5:]))))) for _,t in left).most_common(10))
    else:
        print(line,flush=True)
    if p[:1]==["AVOID"]:
        h=np.array(list(map(int,p[1:]))).reshape(5,5)
        assert h.sum()==81 and np.all((0<=h)&(h<=7)) and verify(h,8) is None
        print("independent exact N48=0: h =",h.tolist(),flush=True)
        for k in range(25):
            M=2*h+1;M.flat[k]-=1
            assert M.sum()==186
            w=verify(M,16)
            print("omit",divmod(k,5),"profile and indexed contribution" if w else "exact N96",
                  w if w else 0,flush=True)
```
