```python
from collections import Counter
from itertools import accumulate, combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess
import numpy as np

# Search the remaining profiles directly. The variables are successive blue
# interfaces. Their Boolean product forces the red closing edges. Every
# state therefore has zero blue cycles, even during a repair. A move can
# repair a red closing edge by cutting all its blue transversals at one
# interface. Convert the result to the requested narrowest-pivot masks.
cpp = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using I=long long;
using Mat=array<array<int,12>,7>;
int k,b,w[7],at[8],n,binom_[13][13];
mt19937 rng;
int rnd(int n){return rng()%n;}
int full(int j){return (1<<w[j])-1;}
int bit(int x){return __builtin_ctz((unsigned)x);}
int pick(int x){int i=rnd(__builtin_popcount((unsigned)x));while(i--)x&=x-1;return bit(x);}
int image(const Mat &A,int z,int m){int v=0;while(m){v|=A[z][bit(m)];m&=m-1;}return v;}
struct Edge{int z,i,j;};
struct Word{int len=0;array<Edge,16> e;};
struct Path{int len=0;array<Edge,16> e;};
I value(const Mat &A, Path *bad=nullptr){
    I lo[84][14]={},hi[84][14]={};
    Word lp[84],hp[84];
    int seen=0;
    for(int x=0;x<n;x++)lo[x][0]=hi[x][0]=1;
    auto process=[&](int z,int i,int mask,int right){
        int x=at[z]+i;
        while(mask){
            int j=31-__builtin_clz((unsigned)mask);mask^=1<<j;
            int y=at[right]+j;
            for(int p=k;p;p--){
                lo[x][p]+=hi[y][p-1];
                hi[y][p]+=lo[x][p-1];
            }
            if(bad){
                Word L=lp[x],H=hp[y];
                Edge e{right==b-1 && z==0 ? b-1:z,i,j};
                auto take=[&](Word &dst,const Word &src,int tail){
                    int p=src.len+1;
                    if(p>k)return;
                    if(p>=dst.len){dst=src;dst.e[dst.len++]=e;}
                    if(p+tail>=k && rnd(++seen)==0){
                        bad->len=p;
                        for(int t=0;t<src.len;t++)bad->e[t]=src.e[t];
                        bad->e[p-1]=e;
                    }
                };
                take(lp[x],H,w[z]-1-i);take(hp[y],L,j);
            }
        }
    };
    for(int i=0;i<w[0];i++){
        int m=1<<i;
        for(int z=0;z<b-1;z++)m=image(A,z,m);
        process(0,i,m,b-1);
    }
    for(int z=0;z<b-1;z++)for(int i=0;i<w[z];i++)
        process(z,i,full(z+1)^A[z][i],z+1);
    I s=0;
    for(int z=0;z<b;z++)for(int i=0;i<w[z];i++)for(int p=1;p<=k;p++)
        s+=lo[at[z]+i][p]*binom_[w[z]-1-i][k-p]
          +hi[at[z]+i][p]*binom_[i][k-p];
    return s;
}
void move1(Mat &A){
    int z=rnd(b-1),i=rnd(w[z]),j=rnd(w[z+1]),mode=rnd(15);
    if(mode<10)A[z][i]^=1<<j;
    else if(mode<12)swap(A[z][i],A[z][rnd(w[z])]);
    else if(mode<14){
        int t=rnd(w[z+1]);
        for(int u=0;u<w[z];u++)
            if(((A[z][u]>>j)^(A[z][u]>>t))&1)A[z][u]^=(1<<j)^(1<<t);
    }else A[z][i]=rnd(1<<w[z+1]);
}
void repair(Mat &A,const Edge &e){
    if(e.z!=b-1){A[e.z][e.i]|=1<<e.j;return;}
    int S[7],T[7];S[0]=1<<e.i;T[b-1]=1<<e.j;
    for(int z=0;z<b-1;z++)S[z+1]=image(A,z,S[z]);
    for(int z=b-2;z>=0;--z){
        T[z]=0;
        for(int i=0;i<w[z];i++)if(A[z][i]&T[z+1])T[z]|=1<<i;
    }
    int z=rnd(b-1);
    if(rnd(4)){
        int best=999,tie=0;
        for(int t=0;t<b-1;t++){
            int cost=0,m=S[t];while(m){
                cost+=__builtin_popcount((unsigned)(A[t][bit(m)]&T[t+1]));
                m&=m-1;
            }
            if(cost<best){best=cost;tie=0;}
            if(cost==best && rnd(++tie)==0)z=t;
        }
    }
    for(int m=S[z];m;m&=m-1)A[z][bit(m)]&=~T[z+1];
}
Mat seed(){
    Mat A{};
    int h=n-(b-1)*k+(k-w[0])+(k-w[b-1]);
    for(int z=0;z<b-1;z++)for(int i=0;i<w[z];i++)for(int j=0;j<w[z+1];j++){
        bool blue;
        if(!z)blue=!(i%2)||j>=h;
        else if(z==b-2)blue=!((w[b-1]-1-j)%2)||w[z]-1-i>=h;
        else blue=w[z]+j-i>=k;
        if(blue)A[z][i]|=1<<j;
    }
    return A;
}
int main(int argc,char **argv){
    k=atoi(argv[1]);b=atoi(argv[2]);int ms=atoi(argv[3]);
    unsigned seednum=13579+k;
    for(int z=0;z<b;z++){w[z]=atoi(argv[z+4]);at[z+1]=at[z]+w[z];seednum=31*seednum+w[z];}
    rng.seed(seednum);n=at[b];
    for(int i=0;i<=12;i++){binom_[i][0]=1;for(int j=1;j<=i;j++)
        binom_[i][j]=binom_[i-1][j-1]+binom_[i-1][j];}
    Mat original=seed(),best=original,A=best;
    I bestv=value(best),v=bestv,it=0;
    auto deadline=chrono::steady_clock::now()+chrono::milliseconds(ms);
    while(bestv && chrono::steady_clock::now()<deadline){
        if(it%650==0){
            A=rnd(6)?best:original;
            int t=rnd(14);while(t--)move1(A);
            v=value(A);
        }
        Mat next=A;
        if(rnd(5)){
            Path bad{};
            value(A,&bad);
            if(bad.len)repair(next,bad.e[rnd(bad.len)]);
            else move1(next);
        }else move1(next);
        I nv=value(next);
        if(nv<bestv){bestv=nv;best=next;}
        double temp=.025+.28*(1-(it%650)/650.);
        if(nv<=v || generate_canonical<double,32>(rng)<exp((log1p(double(v))-log1p(double(nv)))/temp)){
            A=next;v=nv;
        }
        it++;
    }
    cout<<bestv<<" "<<it;
    for(int z=0;z<b-1;z++)for(int i=0;i<w[z];i++)cout<<" "<<best[z][i];
    cout<<"\n";
}
'''

def profiles(k,b):
    def gen(n,t):
        if n==1:
            yield (t,)
            return
        for i in range(t+1):
            for d in gen(n-1,t-i):
                yield (i,)+d
    for d in gen(b,6):
        if d>d[::-1]:
            continue
        ends=tuple(sorted((d[0],d[-1])))
        if ends in ((2,2),(2,3)) or (k==12 and ends==(3,3)):
            yield d

def reconstruct(k,w,packed):
    it=iter(packed)
    A=[[next(it) for _ in range(m)] for m in w[:-1]]
    assert list(it)==[]
    q=min(range(1,len(w)-1),key=w.__getitem__)
    M=[[0]*s for s in w]
    M[q]=[1<<i for i in range(w[q])]
    for z in range(q-1,-1,-1):
        for i,row in enumerate(A[z]):
            for j,m in enumerate(M[z+1]):
                if row>>j&1:M[z][i]|=m
    for z in range(q+1,len(w)):
        for i,row in enumerate(A[z-1]):
            for j in range(w[z]):
                if row>>j&1:M[z][j]|=M[z-1][i]
    return q,M,A

def certify(k,w,q,M,A=None):
    g=[(z,i) for z,s in enumerate(w) for i in range(s)]
    n=len(g);b=len(w)
    B=np.zeros((n,n),dtype=object)
    for x,y in combinations(range(n),2):
        u,i=g[x];v,j=g[y]
        s,t=M[u][i],M[v][j]
        if u==v:blue=False
        elif (u,v)==(0,b-1):blue=not(s&t)
        elif v!=u+1:blue=True
        elif A is not None:blue=(A[u][i]>>j)&1
        elif v<=q:blue=not(t&~s)
        else:blue=not(s&~t)
        B[x,y]=int(blue)
    # Independent DP by the two exact outside vertices. Integer matrix
    # powers count all increasing blue (b-1)-edge paths by their ends.
    red=np.triu(1-B,1)
    D=red.copy(); F=red.copy()
    for _ in range(3,k+2):
        # For x<y: sum F[t,y], x<t<y; or D[x,t], x<t<y.
        D,F=(red*(np.cumsum(F[::-1,:],axis=0)[::-1,:]-F),
             red*(np.cumsum(D,axis=1)-D))
    P=np.linalg.matrix_power(B,b-1)
    return int(D.sum()),int(F.sum()),int((P*B).sum()),int(P.sum())

compiler=next((v for c in ('g++','clang++','c++') if (v:=shutil.which(c))),None)
if not compiler:
    print("Direct repair search not run: no C++ compiler.")
else:
    with TemporaryDirectory(prefix="reflect_repair_") as tmp:
        src=Path(tmp)/"repair.cpp"; exe=Path(tmp)/"repair"
        src.write_text(cpp)
        subprocess.run([compiler,'-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
        record=None
        for b in (5,6,7):
            for k in (11,12):
                best=None; iterations=0; tested=0
                for d in profiles(k,b):
                    w=tuple(k-x for x in d)
                    ms={5:5700,6:3300,7:1800}[b]
                    result=subprocess.check_output([str(exe),*map(str,(k,b,ms,*w))],text=True)
                    raw,steps,*packed=map(int,result.split())
                    q,M,A=reconstruct(k,w,packed)
                    rawcounts=certify(k,w,q,M,A)
                    assert sum(rawcounts[:2])==raw and rawcounts[2]==0,(w,raw,rawcounts)
                    ct=certify(k,w,q,M)
                    assert sum(ct[:2])<=raw and ct[2]==0
                    iterations+=steps;tested+=1
                    item=(sum(ct[:2]),k,b,d,w,q,M,ct)
                    if best is None or item<best:best=item
                    if record is None or item<record:record=item
                    if item[0]==0:
                        print("CERTIFIED COUNTEREXAMPLE (red sum,k,b,d,widths,Q,masks,counts)",item,flush=True)
                        raise SystemExit
                print("k,b",k,b,"profiles",tested,"repair trials",iterations,
                      "best deficit and (direct,reflected,cycles,blue paths)",
                      best[3],best[-1],flush=True)
        print("BEST NON-WITNESS (red sum,k,b,d,widths,Q,ordered masks,counts)",record,flush=True)
```
