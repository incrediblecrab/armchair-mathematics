```python
import math, pickle, shutil, struct, subprocess, tempfile, time
from pathlib import Path
from collections import Counter, defaultdict
from functools import cache
from itertools import product, accumulate
import numpy as np

start=time.monotonic()
tmp=tempfile.TemporaryDirectory(prefix="size14-")
work=Path(tmp.name)
cc=shutil.which("g++") or shutil.which("clang++")
assert cc, "no C++ compiler for the integer chamber kernel"

src=r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=__uint128_t;
struct W {
    U l,h;
    W(long long x=0):l(U(x)),h(x<0?~U(0):0){}
    W(U a,U b):l(a),h(b){}
    W& operator+=(W b){U s=l+b.l; h+=b.h+(s<l);l=s;return *this;}
    friend W operator-(W a,W b){return W(a.l-b.l,a.h-b.h-(a.l<b.l));}
    friend bool operator==(W a,W b){return a.l==b.l && a.h==b.h;}
    friend bool operator!=(W a,W b){return !(a==b);}
};
bool neg(U a){return a>>127;}
bool neg(W a){return a.h>>127;}
string dec(W a){
    bool minus=neg(a);
    if(minus)a=W(0)-a;
    uint64_t limbs[]={uint64_t(a.l),uint64_t(a.l>>64),uint64_t(a.h),uint64_t(a.h>>64)};
    string s;
    do{
        U rem=0;
        for(int j=3;j>=0;--j){U x=(rem<<64)|limbs[j];limbs[j]=x/10;rem=x%10;}
        s+=char('0'+rem);
    }while(limbs[0]|limbs[1]|limbs[2]|limbs[3]);
    if(minus)s+='-';
    reverse(s.begin(),s.end());return s;
}
string dec(U a){return dec(W(a,neg(a)?~U(0):0));}
long long pairs=0,small=0,pos=0,zeroes=0,lines=0,mixed=0,exterior=0;
long long badA=0,badL=0,badM=0,badE=0,uncert=0,withgap=0,badend=0;
int maxbits=0,maxL=0;
template<class I> void run(int ip,int jp,int Q,int T,int sample,const vector<int64_t>& f){
    int L=max(0,T-14),K=L+15;
    maxL=max(maxL,L);
    vector<vector<I>> C(K+1);
    auto actual=[&](I x,int k,int d){
        if(neg(x) && ++badA<=8)
            cout<<"NEGATIVE "<<ip<<" "<<jp<<" k,d,A "<<k<<" "<<d<<" "<<dec(x)<<endl;
    };
    for(int k=1;k<=K;++k){
        int deg=Q*k+T;
        auto& v=C[k];v.assign(deg+1,I(0));
        for(int a=0;a<=Q;++a)
            for(int t=0;t<=T;++t)
                v[a*k+t]+=I(f[a*(T+1)+t]);
        for(int j=0;j<14;++j){
            I sum=I(0);
            for(I& x:v){sum+=x;x=sum;}
        }
        // Exactly reconstruct the numerator: 14 terminal zeros after division.
        for(int d=max(0,deg-13);d<=deg;++d)if(v[d]!=I(0)){
            cerr<<"non-polynomial "<<ip<<" "<<jp<<" "<<k<<" "<<d<<endl;exit(2);
        }
        int lo=-1,hi=-1;bool gap=false,ended=false;
        for(int d=0;d<=deg-14;++d){
            actual(v[d],k,d);
            if(k>L)continue;
            if(v[d]==I(0)){++zeroes;if(lo>=0)ended=true;}
            else{if(!neg(v[d]))++pos;if(ended)gap=true;if(lo<0)lo=d;hi=d;}
        }
        if(k<=L){
            ++small;if(gap)++withgap;
            if(lo<0 || v[lo]!=I(1) || v[hi]!=I(1) || hi!=deg-14)++badend;
        }
        if(sample && k==11)
            cout<<"sample k=11,d=160: "<<dec(v.at(160))<<endl;
    }
    long long before=badL+badM+badE;
    for(int i=0;i<Q;++i){
        for(int s=0;s<=L;++s){
            I v[14];
            for(int h=0;h<14;++h){int k=L+1+h;v[h]=C[k][i*k+s];}
            for(int h=0;h<14;++h){
                ++lines;
                if(neg(v[0]) && ++badL<=6)
                    cout<<"uncertified line "<<ip<<" "<<jp<<" i,s,order,difference "
                        <<i<<" "<<s<<" "<<h<<" "<<dec(v[0])<<endl;
                for(int j=0;j<13-h;++j)v[j]=v[j+1]-v[j];
            }
        }
        I ydiff[14][14];
        for(int x=0;x<14;++x){
            I v[14];
            for(int y=0;y<14-x;++y){
                int k=L+2+x+y;
                v[y]=C[k][i*k+L+1+x];
            }
            for(int b=0;b<14-x;++b){
                ydiff[x][b]=v[0];
                for(int y=0;y<13-x-b;++y)v[y]=v[y+1]-v[y];
            }
        }
        for(int b=0;b<14;++b){
            I v[14];
            for(int x=0;x<14-b;++x)v[x]=ydiff[x][b];
            for(int a=0;a<14-b;++a){
                ++mixed;
                if(neg(v[0]) && ++badM<=6)
                    cout<<"uncertified quadrant "<<ip<<" "<<jp<<" i,a,b,difference "
                        <<i<<" "<<a<<" "<<b<<" "<<dec(v[0])<<endl;
                for(int x=0;x<13-b-a;++x)v[x]=v[x+1]-v[x];
            }
        }
    }
    for(int h=0;h<=L;++h){
        ++exterior;
        I val=C[L+1][(L+1)*Q+h];
        if(neg(val))++badE;
        for(int k=L+2;k<=K;++k)if(C[k][k*Q+h]!=val){
            cerr<<"unstable exterior "<<ip<<" "<<jp<<" "<<h<<endl;exit(3);
        }
    }
    if(before!=badL+badM+badE)++uncert;
}
int main(int argc,char** argv){
    FILE* fp=fopen(argv[1],"rb");if(!fp)return 1;
    int32_t h[6];
    while(fread(h,sizeof(h),1,fp)==1){
        int i=h[0],j=h[1],Q=h[2],T=h[3],bits=h[4];
        vector<int64_t> f((Q+1)*(T+1));
        if(fread(f.data(),8,f.size(),fp)!=f.size())return 4;
        maxbits=max(maxbits,bits);
        if(bits<=127)run<U>(i,j,Q,T,h[5],f);
        else if(bits<=255)run<W>(i,j,Q,T,h[5],f);
        else return 5;
        ++pairs;
    }
    fclose(fp);
    cout<<"pairs "<<pairs<<" max L "<<maxL<<" bound bits "<<maxbits
        <<"\nsmall-k polynomials "<<small<<" positive "<<pos<<" zeros "<<zeroes
        <<" gapped "<<withgap<<" endpoint failures "<<badend
        <<"\nline differences "<<lines<<" mixed differences "<<mixed
        <<" exterior offsets "<<exterior<<"\nactual negatives "<<badA
        <<" negative differences (line,mixed) "<<badL<<" "<<badM
        <<" negative offsets "<<badE<<" uncertified pairs "<<uncert<<endl;
    return pairs!=5593;
}
"""
(work/"ch.cpp").write_text(src)
subprocess.run([cc,"-O3","-std=c++17",str(work/"ch.cpp"),"-o",str(work/"ch")],check=True)

@cache
def parts(n,cap=14):
    if not n:return ((),)
    return tuple((a,)+b for a in range(min(n,cap),0,-1) for b in parts(n-a,a))
P=[parts(n) for n in range(15)]
idx=[{p:i for i,p in enumerate(ps)} for ps in P]
def Q(p):return sum(a*(a-1)//2 for a in p)
def N(p):return sum(i*a for i,a in enumerate(p))
@cache
def pref(p):return tuple(accumulate(p+(0,)*(14-len(p))))
@cache
def dom(p,v):return all(x>=y for x,y in zip(pref(p),pref(v)))
def strict(p,v):
    return 1<len(p)<len(v) and all(pref(p)[i]>pref(v)[i] for i in range(len(v)-1))
@cache
def boxes(p):
    return {(i,j):(w-j-1,sum(v>j for v in p[i+1:])) for i,w in enumerate(p) for j in range(w)}
@cache
def hooks(p):return Counter((a,l+1) for a,l in boxes(p).values())
def factors(p,v):
    z=hooks(p).copy();z.subtract(hooks(v))
    extra=boxes(p).keys()-boxes(v).keys()
    rows={i for i,j in extra};cols={j for i,j in extra}
    for (i,j),(a,l) in boxes(v).items():
        if i in rows and j not in cols:
            A,L=boxes(p)[i,j]
            z[a,l+1]+=1;z[a+1,l]-=1
            z[A,L+1]-=1;z[A+1,L]+=1
    return +z,-z
def slide(x,a,b,sign):
    u,v=x.shape[-2:]
    if a<u and b<v:
        if sign>0:x[:,a:,b:]+=x[:,:u-a,:v-b]
        else:x[:,a:,b:]-=x[:,:u-a,:v-b]
def shiftlim(a,b,u,v):
    return min((u-1)//a if a else 10**6,(v-1)//b if b else 10**6)
J={():np.ones((1,1,1),dtype=np.int64)}
peak={():1}
LIMIT=(1<<62)-1
for n in range(1,15):
    for p in P[n]:
        u,v=Q(p)+1,n+N(p)+1
        out=np.zeros((len(P[n]),u,v),dtype=np.int64)
        groups=defaultdict(list);bound=0
        for ip,mu in enumerate(P[n]):
            if dom(p,mu):groups[mu[0]].append((ip,idx[n-mu[0]][mu[1:]]))
        for sh in product(*(range(lo,hi+1) for hi,lo in zip(p,p[1:]+(0,)))):
            nu=tuple(x for x in sh if x);h=n-sum(nu)
            pairs=[(i,j) for i,j in groups.get(h,()) if dom(nu,P[n-h][j])]
            if not pairs:continue
            ii,jj=map(list,zip(*pairs));pos,neg=factors(p,nu)
            B=peak[nu]<<sum(pos.values())
            for (a,b),m in neg.items():B<<=shiftlim(a,b,u,v).bit_length()*m
            x=np.zeros((len(ii),u,v),dtype=object if B>LIMIT else np.int64)
            prev=J[nu];w=min(v,prev.shape[2])
            x[:,:prev.shape[1],:w]=prev[jj,:,:w]
            for (a,b),m in pos.items():
                for _ in range(m):slide(x,a,b,-1)
            for (a,b),m in neg.items():
                for _ in range(m):
                    s=1
                    while s<=shiftlim(a,b,u,v):
                        slide(x,s*a,s*b,1);s*=2
            bound+=max(int(x.max()),-int(x.min()))
            if out.dtype!=object and bound>LIMIT:out=out.astype(object)
            out[ii]+=x.astype(out.dtype,copy=False)
        peak[p]=max(int(out.max()),-int(out.min()))
        J[p]=out.astype(np.int64) if out.dtype==object and peak[p]<=LIMIT else out
assert J[(2,)][idx[2][(1,1)]].tolist()==[[1,-2,1],[1,-2,1]]
ps=P[14];m=len(ps)
H={}
for p in ps:
    x=J[p][:,0,:].astype(object)
    for (a,b),mult in hooks(p).items():
        if not a:
            for _ in range(mult):
                s=b
                while s<x.shape[1]:
                    x[:,s:]+=x[:,:-s];s*=2
    assert x[idx[14][p],0]==1 and not np.any(x[idx[14][p],1:])
    H[p]=x
def pack(c,b):
    v=0
    for a in reversed(c):v=(v<<b)+int(a)
    return v
def unpack(v,b):
    v=int(v);mask=(1<<b)-1;half=1<<(b-1);c=[]
    while v:
        a=((v+half)&mask)-half;c.append(a);v=(v-a)>>b
    return c
norm=[[sum(map(abs,H[p][j])) for j in range(m)] for p in ps]
upper=[[r for r in range(i+1,m) if norm[i][r]] for i in range(m)]
D=[[0]*m for p in ps]
for i in reversed(range(m)):
    D[i][i]=1
    for r in upper[i]:
        for j in range(r,m):D[i][j]+=norm[i][r]*D[r][j]
b=2+int(max(map(max,D))).bit_length()
G=[[0]*m for p in ps]
for i in reversed(range(m)):
    G[i][i]=1
    for r in upper[i]:
        h=pack(H[ps[i]][r],b)
        for j in range(r,m):
            if G[r][j]:G[i][j]-=h*G[r][j]
gc={(i,j):unpack(G[i][j],b) for i in range(m) for j in range(i,m) if G[i][j]}
assert all(dom(ps[i],ps[j]) and sum(map(abs,c))<=D[i][j] for (i,j),c in gc.items())
jb=max(peak[p]*J[p].shape[2] for p in ps)
b=(jb*m*max(sum(map(abs,c)) for c in gc.values())).bit_length()+2
bycol=[[] for p in ps]
for (i,j),c in gc.items():bycol[j].append((i,pack(c,b)))
col=[1]
for r in range(1,15):
    y=col+[0]*r
    for h,z in enumerate(col):y[h+r]-=z
    col=y
print("HL inverse entries",len(gc),"product radix bits",b,"seconds",round(time.monotonic()-start,1),flush=True)
nf=largest=0
with (work/"pairs.bin").open("wb") as file:
    for i,p in enumerate(ps):
        x=J[p];E=np.zeros(x.shape[:2],dtype=object)
        for h in reversed(range(x.shape[2])):E=(E<<b)+x[:,:,h]
        for j,v in enumerate(ps):
            st=strict(p,v)
            if not (st or i==j or j==m-1):continue
            z=E[j].copy()
            for r,g in bycol[j]:
                if r!=j and dom(p,ps[r]):z+=E[r]*g
            layers=[unpack(w,b) for w in z]
            T=max(map(len,layers))-1
            assert T>=0 and T<=14+N(v) and (i==j or not layers[0])
            if i==j:
                ck=[1]+[0]*Q(p)
                for (a,t),mult in hooks(p).items():
                    for _ in range(mult):
                        for h in reversed(range(len(ck)-a)):ck[h+a]-=ck[h]<<(t*b)
                assert ck==list(z)
            if j==m-1:assert all(not a for a in layers[:-1]) and layers[-1]==col
            if not st:continue
            q=Q(p);assert len(layers)==q+1
            mx=max(max(map(abs,c),default=0) for c in layers)
            largest=max(largest,mx);assert mx<1<<63
            A=np.zeros((q+1,T+1),dtype="=i8")
            for h,c in enumerate(layers):A[h,:len(c)]=c
            l1=sum(sum(map(abs,c)) for c in layers)
            deg=q*(max(0,T-14)+15)+T
            # Bounds every prefix sum and every mixed difference of order <=13.
            bits=((l1*math.comb(deg+13,13))<<13).bit_length()
            sample=int(p==(7,4,2,1) and v==(4,3,2,2,1,1,1))
            file.write(struct.pack("=6i",i,j,q,T,bits,sample));file.write(A.tobytes())
            nf+=1
assert nf==5593
print("strict coordinates",nf,"largest |[q^a t^b]F|",largest,
      "seconds before chamber kernel",round(time.monotonic()-start,1),flush=True)
subprocess.run([str(work/"ch"),str(work/"pairs.bin")],check=True)
print("total seconds",round(time.monotonic()-start,1))
tmp.cleanup()
```
