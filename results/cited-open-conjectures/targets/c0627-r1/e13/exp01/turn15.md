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

# Recover only the 1,873 boxes actually left open, not their parent classes.
phys = set(map(int, """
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
encoded = r"""c-rk!O=uHQ5dL<vO}2?YDMSrc$Wkw!OcW`_3fV*aDOK?xcq#-hdN3M6q!*Lj=2E@1-t=S-q9RBY!4@e=ipPi-l^`{AYdly)6DuXrba#9&*|fIBmZC>LSl-Oed^6vhc>q8T)UiMmX2(am{VLgtEOWA%??hVx#e%a~6Ijr6;mG|ORnMyu7GdpH8iq5quMKOXOrxVzBD(lA7u|0a_NLyM#F6AdE%y5HiFSCo$v$O~W$=_jqB6~snaFZ%N_(5Go}rGuFZz`yM0yaAm%2#OIx^}7iMsnvj^$>rb``?xQgzf@w|8DBhgMSJ3fC2q#Ysh$bj2$T<Xf<PlBP^@(4`8MEaCTbXX7B(NX%pZQiJY?H)a$+oZ>eM@WH}?&CS7dCo;Ky)BRySW98?~WF}Rr*hCpUkHSjJ2!_kOr{K14P@ZG=bZ9CPR#*i5_m;JX)^t_I7nEhO=5*9Z<j;dLW+{;NL__17Q2b0`);1ebV0b=>u=gW!X~I&u)g!+1VkX|TYfF)t0mgq8>%|`NFk|Q)Y?wxk5}AAu!_rPTj`3P|5mA|7Rb5%=+ySDPG3H`!g8Qd`JSWO-^Z9r*DIe^iX#sLW$izz^-R8wj7yQi4-s-PjcVS(`FPl4XEh&k5l<$5(kG?s+a5Q2bTAk{{UqX{1%Ns}^k{{TcdtVTso{d@oMXbLtL-{(#44KJR8%rJ^q@P2BcJ)^0nuRCW3lnwTfi%9+PW(#<0{&xT_yyY)>va"""
flags = np.unpackbits(np.frombuffer(zlib.decompress(base64.b85decode(encoded)), np.uint8),
                      bitorder="little")
assert len(flags) == 11392 and flags.sum() == 1873
fs = [f for f in itertools.product(range(5), repeat=5)
      if tuple(sorted(f,reverse=True)) == f
      and sum(max(5,8*t) for t in f) <= 81 <= sum(min(35,8*t+7) for t in f)]
orb = [sorted(p for p in set(itertools.permutations(f)) if p[1]>=p[2]>=p[3]) for f in fs]
tasks = []
for i in range(len(fs)):
    for j in range(i+1):
        if i*(i+1)//2+j in phys:
            tasks.extend(r+c for r in orb[i] for c in orb[j] if i!=j or c<=r)
assert len(tasks)==len(flags)
tasks = [t for t,f in zip(tasks,flags) if f]

# New branching rule: choose margins by the minimax upper bound on the
# deficiency, using all rectangle lower bounds (not a degree-only score).
# For a chosen r, all c can be screened in 32 operations each. Keep near-best
# pairs, then test their individual maximizing cuts. In EACH child propagate
# the bound from EVERY competing cut, including incomparable cuts. The bound
# varies with the unknown value of the chosen rectangle and stays active.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using P=array<int,5>;
struct Box {alignas(64) short l[1024]{},u[1024]{};};
struct Margin {P v; alignas(64) short s[32]{};};
struct Cut{short z,t;};
struct Clause{bool built=false,bad=false;vector<Cut> cs;};
struct Branch{int r,c,z,t;};
struct Cross{short a,b; signed char k,l,rev,eps;};
struct Candidate{int score,r,c;bool operator<(const Candidate& b)const{
    if(score!=b.score)return score<b.score;if(r!=b.r)return r<b.r;return c<b.c;
}};
vector<Cross> cross0[1024];
vector<Margin> v;
vector<Clause> memo;
vector<Branch> hist;
vector<int> rs,cs;
Box base;
int sz[32],nm,local,budget,answer[25];
long long nodes=0,win=0,emptyb=0,fullcomp=0;
auto st=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-st).count();}
double stop;
int id(int i,int j){return 32*i+j;}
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
    for(int i=1;i<32;i++)for(int j=1;j<32;j++){
        int z=id(i,j),a=sz[i]*sz[j];
        base.l[z]=max(0,81-7*(25-a));base.u[z]=min(7*a,81);
        if(sz[i]>=4&&sz[j]>=4&&a<25)base.u[z]=min<int>(base.u[z],a==16?73:76);
        for(int rev=0;rev<2;rev++){
            int ii=rev?j:i,jj=rev?i:j;
            for(int k=ii;;k=(k-1)&ii){
                for(int l=31^jj;;l=(l-1)&(31^jj)){
                    if(k||l){
                        int ni=ii^k,nj=jj|l,nz=rev?id(nj,ni):id(ni,nj);
                        int eps=sz[k]>sz[l]||(sz[k]==sz[l]&&nz<z);
                        cross0[z].push_back({(short)(rev?id(l,ni):id(ni,l)),
                            (short)(rev?id(jj,k):id(k,jj)),(signed char)k,(signed char)l,
                            (signed char)rev,(signed char)eps});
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
Clause &clause(int r,int c){
    Clause&p=memo[r*nm+c];if(p.built)return p;p.built=true;
    for(int i=1;i<32;i++)for(int j=1;j<32;j++){
        int z=id(i,j),t=v[r].s[i]+v[c].s[j]-48;
        if(t<=base.l[z])continue;
        if(t>base.u[z]){p.bad=true;p.cs.clear();return p;}
        bool ok=true;
        for(int a=0;a<5;a++){
            if((i>>a&1)?!v[r].v[a]:v[r].v[a]>7*sz[j])ok=false;
            if((j>>a&1)?!v[c].v[a]:v[c].v[a]>7*sz[i])ok=false;
        }
        if(ok)p.cs.push_back({(short)z,(short)t});
    }
    return p;
}
int delta(Cross e,int r,int c){
    return (e.rev?v[r].s[e.l]-v[c].s[e.k]:v[c].s[e.l]-v[r].s[e.k])+e.eps;
}
bool possible(const Box&x,int r,int c,Cut q){
    for(auto e:cross0[q.z])
        if(x.u[e.a]-x.l[e.b]<delta(e,r,c))return false;
    return true;
}
bool enforce(Box&x,Branch b){
    int i=b.z/32,j=b.z%32;
    int maxdef=b.t-x.l[b.z], mindef=1;
    if(maxdef<1)return false;
    for(int k=1;k<32;k++){
        int row=v[b.r].s[k]-48;
        for(int l=1;l<32;l++){
            int z=id(k,l),t=row+v[b.c].s[l];
            int eps=sz[k]+sz[l]<sz[i]+sz[j]||
                (sz[k]+sz[l]==sz[i]+sz[j]&&z<b.z);
            x.l[z]=max<int>(x.l[z],t+eps-maxdef);
            mindef=max(mindef,t+eps-x.u[z]);
        }
    }
    if(mindef>maxdef)return false;
    x.u[b.z]=min<int>(x.u[b.z],b.t-mindef);
    for(auto e:cross0[b.z]){
        int d=delta(e,b.r,b.c);
        if(x.u[e.a]-x.l[e.b]<d)return false;
        x.l[e.a]=max<int>(x.l[e.a],x.l[e.b]+d);
        x.u[e.b]=min<int>(x.u[e.b],x.u[e.a]-d);
    }
    return true;
}
inline bool rel(Box&x,int a,int b,int c){
    x.l[c]=max<int>(x.l[c],x.l[a]+x.l[b]);x.u[c]=min<int>(x.u[c],x.u[a]+x.u[b]);
    if(x.l[c]>x.u[c])return false;
    x.l[a]=max<int>(x.l[a],x.l[c]-x.u[b]);x.u[a]=min<int>(x.u[a],x.u[c]-x.l[b]);
    if(x.l[a]>x.u[a])return false;
    x.l[b]=max<int>(x.l[b],x.l[c]-x.u[a]);x.u[b]=min<int>(x.u[b],x.u[c]-x.l[a]);
    return x.l[b]<=x.u[b];
}
bool prop(Box&x,bool root){
    for(int p=0;p<(root?3:2);p++){
        if(!hist.empty()){
            if(!enforce(x,hist.back()))return false;
            if(!p)for(int a=0;a+1<(int)hist.size();a++)if(!enforce(x,hist[a]))return false;
        }
        for(int i=1;i<32;i++){
            int a=i&(i-1),b=i^a;if(!a)continue;
            for(int j=1;j<32;j++)
                if(!rel(x,id(a,j),id(b,j),id(i,j))||!rel(x,id(j,a),id(j,b),id(j,i)))return false;
        }
        for(int i=1;i<16;i++)for(int j=1;j<32;j++)
            if(!rel(x,id(i,j),id(31^i,j),id(31,j))||!rel(x,id(j,i),id(j,31^i),id(j,31)))return false;
        // h(I,J)-h(Ic,Jc) = degree(I)+degree(J)-81.
        for(int i=1;i<31;i++)for(int j=1;j<31;j++){
            int z=id(i,j),w=id(31^i,31^j),a=id(i,31),b=id(31,j);
            x.l[z]=max<int>(x.l[z],x.l[w]+x.l[a]+x.l[b]-81);
            x.u[z]=min<int>(x.u[z],x.u[w]+x.u[a]+x.u[b]-81);
            if(x.l[z]>x.u[z])return false;
        }
        for(int m=1;m<32;m++)for(int k=1;k<3;k++)if((m&(3<<k))==(2<<k)){
            int p=m^(3<<k);
            for(int rev=0;rev<2;rev++){
                int a=rev?id(31,p):id(p,31),b=rev?id(31,m):id(m,31);
                x.l[a]=max(x.l[a],x.l[b]);x.u[b]=min(x.u[b],x.u[a]);
                if(x.l[a]>x.u[a]||x.l[b]>x.u[b])return false;
            }
        }
    }
    return true;
}
vector<int> ranked(const Box&x,const vector<int>& a,bool row){
    int l[5],u[5],mid[5],s=0;
    for(int i=0;i<5;i++){
        int z=row?id(1<<i,31):id(31,1<<i);
        l[i]=x.l[z];u[i]=x.u[z];s+=(mid[i]=l[i]+u[i]);
    }
    vector<pair<int,int>> scored;
    for(int r:a){
        int cost=0;bool ok=true;
        for(int i=0;i<5;i++){
            int w=v[r].v[i];if(w>u[i]){ok=false;break;}
            cost+=abs(s*w-48*mid[i])+4*s*max(0,w-l[i]);
        }
        if(ok)scored.push_back({cost,r});
    }
    sort(scored.begin(),scored.end());vector<int> ret;
    for(auto p:scored)ret.push_back(p.second);return ret;
}
int dfs(Box &x,bool root){
    if(++local>budget)return -1;
    if(((++nodes)&127)==0&&sec()>stop)return -1;
    if(!prop(x,root)){emptyb++;return 0;}
    auto rv=ranked(x,rs,true),cv=ranked(x,cs,false);
    int nr=rv.size(),nc=cv.size(),br=-1,bc=-1,qbest=1000000000;
    vector<Cut> best,opts;
    // The full-domain minimax screening also discards pairs already blocked
    // by any currently known rectangle upper bound. An empty candidate
    // list in a truncated pass is not used as a proof.
    for(int pass=0;pass<2&&br<0;pass++){
        int lim=pass?nr:min(nr,root?22:14);
        vector<Candidate> pool;
        for(int a=0;a<lim;a++){
            int r=rv[a];
            alignas(64) short d[32]{},e[32]{};
            for(int j=0;j<32;j++)d[j]=e[j]=-120;
            for(int i=1;i<32;i++)for(int j=0;j<32;j++){
                d[j]=max<int>(d[j],v[r].s[i]-x.l[id(i,j)]);
                e[j]=max<int>(e[j],v[r].s[i]-x.u[id(i,j)]);
            }
            d[0]=e[0]=-120;
            for(int b=0;b<nc;b++){
                int c=cv[b];short hi=-120,lo=-120;
                for(int j=0;j<32;j++){
                    hi=max<short>(hi,d[j]+v[c].s[j]);
                    lo=max<short>(lo,e[j]+v[c].s[j]);
                }
                if(lo>48)continue;
                if(hi<=48){win++;return 0;}
                pool.push_back({(hi-48)*256+min(255,a+b),r,c});
            }
        }
        // Only a heuristic cap in the first pass; the second pass never
        // declares every pair blocked without checking the entire pool.
        if(!pass&&pool.size()>24){
            nth_element(pool.begin(),pool.begin()+24,pool.end());pool.resize(24);
        }
        sort(pool.begin(),pool.end());
        for(auto g:pool){
            int r=g.r,c=g.c;auto &p=clause(r,c);if(p.bad)continue;
            opts.clear();int loss=0;bool abandon=false;
            for(auto q:p.cs)if(x.l[q.z]<q.t&&possible(x,r,c,q)){
                opts.push_back(q);
                loss+=min(16,q.t-x.l[q.z]);
                if(32*(int)opts.size()+loss>=qbest){abandon=true;break;}
            }
            if(abandon)continue;
            if(opts.empty()){win++;return 0;}
            br=r;bc=c;best=opts;qbest=32*opts.size()+loss;
            if(pass)break;
        }
    }
    if(br>=0){
        for(auto q:best){
            Box y=x;y.u[q.z]=min<short>(y.u[q.z],q.t-1);
            hist.push_back({br,bc,q.z,q.t});
            int k=dfs(y,false);hist.pop_back();if(k)return k;
        }
        return 0;
    }
    fullcomp++;
    int q=-1;
    for(int i=0;i<5;i++)for(int j=0;j<5;j++){
        int z=id(1<<i,1<<j);
        if(x.l[z]<x.u[z]&&(q<0||x.u[z]-x.l[z]>x.u[q]-x.l[q]))q=z;
    }
    if(q>=0){
        int t=(x.l[q]+x.u[q])/2;Box y=x;y.u[q]=t;
        int k=dfs(y,false);if(k)return k;x.l[q]=t+1;return dfs(x,false);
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
            if(v[r].v[i]>x.u[id(1<<i,31)])a=false;
            if(v[r].v[i]>x.u[id(31,1<<i)])b=false;
        }
        if(a)rs.push_back(r);if(b)cs.push_back(r);
    }
    return dfs(x,true);
}
int main(){
    init();vector<array<int,10>> tasks;array<int,10> t;
    while(cin>>t[0]){for(int j=1;j<10;j++)cin>>t[j];tasks.push_back(t);}
    vector<int> todo(tasks.size());iota(todo.begin(),todo.end(),0);
    stop=sec()+235;
    for(int lim:{100,800,4000,20000,1000000000}){
        vector<int> left;budget=lim;
        for(int i:todo){
            if(sec()>=stop){left.push_back(i);continue;}
            int k=run(tasks[i]);
            if(k==1){printf("AVOID");for(int a:answer)printf(" %d",a);puts("");return 0;}
            if(k<0)left.push_back(i);
        }
        todo.swap(left);
        printf("allowance %d: open %zu/%zu; visits %lld, common margins %lld, infeasible domains %lld, completion calls %lld, %.2fs\n",
               lim,todo.size(),tasks.size(),nodes,win,emptyb,fullcomp,sec());fflush(stdout);
        if(todo.empty()||sec()>=stop)break;
    }
    printf("OPEN");for(int i:todo)printf(" %d",i);puts("");
}
'''
with tempfile.TemporaryDirectory() as tmp:
    path=os.path.join(tmp,"minimax")
    cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-O3","-march=native","-std=c++17","-x","c++","-","-o",path],
                   input=src,text=True,check=True)
    job=subprocess.run([path],input="\n".join(" ".join(map(str,t)) for t in tasks),
                       capture_output=True,text=True,check=True,timeout=253)

A=np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1]])
B=np.array([[(m>>j)&1 for j in range(5)] for m in range(32)])
def verify(h,q):
    # Enumerate independently via direct coordinate congruences, not the
    # parametrized affine relation used by the symbolic program.
    cap=np.maximum(h.sum(0),h.sum(1))
    v=[]
    for a,b,c,d in itertools.product(*(range(int(z)+1) for z in cap[:4])):
        e=6*q-a-b-c-d
        if not 0<=e<=cap[4] or (c+d+e)%q or (b+d+e)%q or (b+c+e)%q:continue
        v.append((a,b,c,d,e))
    v=np.array(v,dtype=int).reshape(-1,5)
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
        ordered=sorted(p for o in orb for p in o)
        pos={p:i for i,p in enumerate(ordered)}
        out=np.zeros(42778,dtype=np.uint8)
        shapes=set()
        for t in left:
            a,b=sorted((pos[t[:5]],pos[t[5:]]),reverse=True)
            out[a*(a+1)//2+b]=1
            shapes.add(tuple(sorted((tuple(sorted(t[:5])),tuple(sorted(t[5:]))))))
        assert out.sum()==len(left)
        print("unrestricted search: open labelled boxes",len(left),"/42778; open physical classes",len(shapes),"/780")
        print("standalone resume: all legal middle-sorted floor tuples in lex order, triangular index a*(a+1)//2+b, a>=b; little-bit pack,zlib,base85",
              base64.b85encode(zlib.compress(np.packbits(out,bitorder="little"),9)).decode())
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
