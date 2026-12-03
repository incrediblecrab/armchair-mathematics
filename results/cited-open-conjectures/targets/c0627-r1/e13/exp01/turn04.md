```python
import itertools
import math
import os
import shutil
import subprocess
import tempfile

import networkx as nx
import numpy as np

A = np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1]])
B = np.array([[(m >> j) & 1 for j in range(5)] for m in range(32)])

def compositions(n, d):
    if d == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for z in compositions(n-i, d-1):
                yield (i,)+z

def margins(q):
    out = []
    for t in range(q):
        b = np.array([(-t)%q,t,t,t,(-2*t)%q])
        for z in compositions((6*q-int(b.sum()))//q, 5):
            out.append(b+q*np.array(z))
    v = np.array(out)
    assert np.all(v.sum(1)==6*q) and not np.any((v@A)%q)
    return v, v@B.T

v, _ = margins(8)
assert len(v)==595

# Avoidance is downward closed. Optimize the length of an avoiding box instead
# of minimizing the number of witnesses at a fixed length. All 25 entries are
# free. A successful box of length >=81 can be trimmed to exactly 81.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
using H=array<int,25>;
using P=array<int,5>;
P V[595];
U ok[32][49][10];
U seed=0x5ca7a381d178b53fULL;
U rnd(){seed^=seed<<13;seed^=seed>>7;return seed^=seed<<17;}
int pick(int n){return rnd()%n;}
template<class T> void shuffle0(T& a){
    for(int i=int(a.size())-1;i>0;--i)swap(a[i],a[pick(i+1)]);
}
int length(const H&h){return accumulate(h.begin(),h.end(),0);}
long long calls=0,steps=0,restarts=0;
int best=-1;
H record;
auto startT=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-startT).count();}
bool has(const H& h){
    calls++;
    int a[5][32]={},ct[5]={};
    for(int i=0;i<5;i++){
        for(int j=0;j<5;j++)ct[j]+=h[5*i+j];
        for(int m=1;m<32;m++)
            a[i][m]=a[i][m&(m-1)]+h[5*i+__builtin_ctz(unsigned(m))];
    }
    U cols[10],rows[10],cr=0,rr=0;
    for(int k=0;k<10;k++){
        U c=~U(0),r=~U(0);
        for(int u=0;u<5;u++){
            c&=ok[1<<u][ct[u]][k];r&=ok[1<<u][a[u][31]][k];
        }
        cr|=(cols[k]=c);rr|=(rows[k]=r);
    }
    if(!cr||!rr)return false;
    const int masks[30]={1,2,4,8,16,30,29,27,23,15,
        3,5,9,17,6,10,18,12,20,24,28,26,22,14,25,21,13,19,11,7};
    for(int k=0;k<10;k++)for(U bits=rows[k];bits;bits&=bits-1){
        int i=64*k+__builtin_ctzll(bits);
        U f[10];copy(cols,cols+10,f);
        bool live=true;
        for(int m:masks){
            int b=0;
            for(int u=0;u<5;u++)b+=min(V[i][u],a[u][m]);
            if(b==48)continue;
            U any=0;for(int j=0;j<10;j++)any|=(f[j]&=ok[m][b][j]);
            if(!any){live=false;break;}
        }
        if(live)return true;
    }
    return false;
}
void notice(const H&h){
    int n=length(h);
    if(n<=best)return;
    best=n;record=h;
    printf("record %d after %lld oracle calls at %.1fs:",n,calls,sec());
    for(int x:h)printf(" %d",x);
    puts("");fflush(stdout);
}
// Given an avoiding lower box, find its largest avoiding capacity in one
// coordinate. Every rejected value also rejects all higher values.
void raise(H&h,int i,int high=7){
    int lo=h[i];if(lo==high)return;
    h[i]=high;
    if(!has(h))return;
    if(high-lo>2){
        h[i]=lo+1;
        if(has(h)){h[i]=lo;return;}
        lo++;
    }
    while(high-lo>1){
        h[i]=(high+lo)/2;
        if(has(h))high=h[i];else lo=h[i];
    }
    h[i]=lo;
}
void fill(H&h){
    array<int,25> order;iota(order.begin(),order.end(),0);shuffle0(order);
    for(int i:order)raise(h,i);
    notice(h);
}
vector<H> elite;
void keep(const H&h){
    if(length(h)<best-6)return;
    int pos=-1,dist=1000;
    for(int i=0;i<(int)elite.size();i++){
        int d=0;for(int j=0;j<25;j++)d+=abs(h[j]-elite[i][j]);
        if(d<dist)dist=d,pos=i;
    }
    if(dist==0)return;
    if(dist<14){
        if(length(h)>=length(elite[pos]))elite[pos]=h;
        return;
    }
    if(elite.size()<40){elite.push_back(h);return;}
    int w=pick(40);
    for(int i=0;i<5;i++){int j=pick(40);if(length(elite[j])<length(elite[w]))w=j;}
    if(length(h)>=length(elite[w]))elite[w]=h;
}
int main(){
    for(int i=0;i<595;i++){
        for(int &x:V[i])if(!(cin>>x))return 2;
        for(int m=0;m<32;m++){
            int t=0;for(int j=0;j<5;j++)if(m>>j&1)t+=V[i][j];
            for(int u=t;u<=48;u++)ok[m][u][i/64]|=U(1)<<(i%64);
        }
    }
    H hard={7,7,0,2,7, 0,1,0,7,7, 0,0,0,0,0, 1,0,0,7,7, 7,7,0,7,7};
    if(!has(hard))abort();
    int nextprint=40;
    while(sec()<231 && best<81){
        H h{};
        int seedmode=pick(10);
        if(!restarts||seedmode<2){
            h=hard;
            array<int,25> order;iota(order.begin(),order.end(),0);shuffle0(order);
            for(int i:order){
                if(!has(h))break;
                if(h[i])h[i]-=1+pick(h[i]);
            }
        }else if(!elite.empty()&&seedmode<8){
            h=elite[pick(elite.size())];
            for(int i=0;i<1+int(restarts%7);i++)h[pick(25)]=0;
        }
        if(has(h))h.fill(0);
        fill(h);keep(h);restarts++;
        int top=length(h);
        H home=h;
        int budget=80+pick(350),stale=0;
        for(int n=0;n<budget && best<81;n++){
            if((steps++&1023)==0&&sec()>=231)break;
            H z=h;int typ=pick(12);
            if(typ<5){
                int cuts=1+pick(typ<3?3:8);
                for(int s=0;s<cuts;s++){
                    int i=pick(25);
                    if(z[i])z[i]-=(typ==0?1:1+pick(z[i]));
                }
            }else if(typ<8){
                // Force a new cell upward, then repair the obstruction by
                // decreasing other cells. Try every one-cell repair first.
                int i=pick(25);if(z[i]==7)continue;
                z[i]+=1+pick(7-z[i]);
                if(has(z)){
                    int loss=100,chosen=-1,keepval=0,ties=0;
                    array<int,25> o;iota(o.begin(),o.end(),0);shuffle0(o);
                    for(int j:o)if(j!=i&&z[j]){
                        int orig=z[j];
                        z[j]=max(0,orig-loss);
                        if(!has(z)){
                            raise(z,j,orig);
                            int d=orig-z[j];
                            if(d<loss)loss=d,ties=0;
                            if(d==loss&&!pick(++ties))chosen=j,keepval=z[j];
                        }
                        z[j]=orig;
                    }
                    if(chosen>=0)z[chosen]=keepval;
                    else for(int j:o)if(j!=i&&z[j]){
                        z[j]=pick(z[j]);
                        if(!has(z))break;
                    }
                    if(has(z))continue;
                }
            }else if(typ<10){
                int i=pick(5),j=pick(5);
                if(typ==8)for(int k=0;k<5;k++)swap(z[5*i+k],z[5*j+k]);
                else for(int k=0;k<5;k++)swap(z[5*k+i],z[5*k+j]);
                if(has(z))continue;
            }else{
                int i=pick(5),j=pick(5);
                for(int k=0;k<5;k++){
                    if(!pick(2))z[5*i+k]=0;
                    if(!pick(2))z[5*k+j]=0;
                }
            }
            fill(z);int nz=length(z),nh=length(h);
            if(nz>top){top=nz;home=z;stale=0;keep(z);}
            else stale++;
            if(nz>=nh||(!pick(4)&&nh-nz<=1+pick(5)))h=z;
            if(stale>50){h=home;stale=0;}
            if((steps&63)==0)keep(h);
        }
        keep(home);
        if(sec()>=nextprint){
            printf("progress %.1fs: best %d, starts %lld, proposals %lld, oracle calls %lld\n",
                   sec(),best,restarts,steps,calls);fflush(stdout);nextprint+=40;
        }
    }
    if(has(record))abort();
    printf("FINAL %d",best);for(int x:record)printf(" %d",x);puts("");
    printf("oracle calls %lld proposals %lld restarts %lld\n",calls,steps,restarts);
}
'''

cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as tmp:
    path = os.path.join(tmp,"extremal")
    subprocess.run([cc,"-O3","-std=c++17","-x","c++","-","-o",path],
                   input=src,text=True,check=True)
    p = subprocess.run([path],input="\n".join(" ".join(map(str,r)) for r in v),
                       capture_output=True,text=True,check=True,timeout=245)
print(p.stdout,flush=True)
line, = (s for s in p.stdout.splitlines() if s.startswith("FINAL "))
n,*raw = map(int,line.split()[1:])
h = np.array(raw).reshape(5,5)
assert n==h.sum() and np.all((0<=h)&(h<=7))

def check(H,q):
    vv, ss = margins(q)
    ci = np.flatnonzero(np.all(vv<=H.sum(0),axis=1))
    hj = H@B.T
    count,first = 0,None
    for i in np.flatnonzero(np.all(vv<=H.sum(1),axis=1)):
        bound = np.minimum(vv[i,:,None],hj).sum(0)
        js = ci[np.all(ss[ci]<=bound,axis=1)]
        count += len(js)
        if first is None and len(js):
            first = (vv[i],vv[js[0]])
    if first is None:
        return 0,None
    R,C = first
    G = nx.DiGraph()
    for i in range(5):
        G.add_edge(10,i,capacity=int(R[i]))
        G.add_edge(5+i,11,capacity=int(C[i]))
        for j in range(5):
            G.add_edge(i,5+j,capacity=int(H[i,j]))
    f,flow = nx.maximum_flow(G,10,11)
    x = np.array([[flow[i][5+j] for j in range(5)] for i in range(5)])
    assert x.sum()==f==6*q and np.all((x>=0)&(x<=H))
    assert not np.any((x.sum(0)@A)%q) and not np.any((x.sum(1)@A)%q)
    return count,(x.tolist(),math.prod(math.comb(int(a),int(b)) for a,b in zip(H.flat,x.flat)))

assert check(h,8)==(0,None)
print("independent exact N48 = 0 at length",n,"h =",h.tolist(),flush=True)
if n>=81:
    while h.sum()>81:
        h.flat[np.argmax(h)]-=1
    assert check(h,8)==(0,None)
    print("total-81 avoiding h:",h.tolist(),flush=True)
    for i in range(25):
        M=2*h+1
        M.flat[i]-=1
        assert M.sum()==186 and M.max()<=15
        k,w=check(M,16)
        print("omit",divmod(i,5),"feasible margin pairs",k,
              "profile and indexed contribution" if k else "exact N96",w if k else 0,flush=True)
else:
    ext=[]
    for i in np.flatnonzero(h.ravel()<7):
        H=h.copy()
        H.flat[i]+=1
        k,w=check(H,8)
        assert k>0
        ext.append((divmod(int(i),5),k))
    print("one-unit extensions (cell, exact feasible pair count):",ext)
```
