```python
from math import gcd, isqrt
from pathlib import Path
import tempfile, subprocess, time

def root(x, k):
    lo, hi = 0, 1 << ((x.bit_length()+k-1)//k)
    while hi-lo > 1:
        m = (lo+hi)//2
        if m**k <= x: lo = m
        else: hi = m
    return hi if hi**k <= x else lo

td = Path(tempfile.mkdtemp(prefix="squares57_"))
print("workspace", td, flush=True)
rows = []
for k in (1,2):
    pc = 56*112**11//k**12
    a,b = 2**72*k**21, 7**7*112**21
    joint = b*pc**3//a
    wc,tc = root(joint//29**12,24),root(joint,36)
    pp = {}
    for p in range(2 if k==1 else 3,wc+1):
        if all(p%i for i in range(2,isqrt(p)+1)):
            u=p
            while u<=wc:
                pp[u]=p
                u*=p
    ts={1}|{d for d in pp if d<=tc}
    ts.update(d*e for d in pp if d*d<tc for e in pp if d<e and d*e<=tc and pp[d]!=pp[e])
    for t in sorted(ts):
        for w in sorted(pp):
            if w>112*t//k: break
            if w<max(31,t) or gcd(w,t)>1: continue
            c=a*w**24*max(29,t)**12
            if c>b*pc**3: continue
            # For each possible second-heaviest weight v, the minimum P
            # scales as v^4; retain the numerator and denominator separately.
            base=root((a*w**24-1)//b,3)
            pmin=1+root((c-1)//b,3)
            rows.append(f"{k} {t} {w} {base} {pmin} {pc}\n")
(td/"rows").write_text("".join(rows))
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <fstream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using U=unsigned long long; using B=__uint128_t;
B parse(string s){B x=0;for(char c:s)x=x*10+c-'0';return x;}
string text(B x){string s;do{s+=char('0'+x%10);x/=10;}while(x);reverse(s.begin(),s.end());return s;}
U sq(U n){return n*n;}
constexpr int K=102000;
int sp[K],nf[K],pr[K][7],ex[K][7],big[K];
struct Opt{U v;int n,top,first,second;};
void opts(int x,int y,int lo,int hi,int w,U forbid,U lower,vector<Opt>& out){
    out.clear();int a=abs(x-y),b=x+y;assert(a&&b<K);
    if(nf[a]+nf[b]<lo || U(a)*b<lower)return;
    int p[14],e[14],n=0,i=0,j=0;
    while(i<nf[a]||j<nf[b]){
        int u=i<nf[a]?pr[a][i]:K,v=j<nf[b]?pr[b][j]:K,z=min(u,v),h=0;
        if(u==z)h+=ex[a][i++];
        if(v==z)h+=ex[b][j++];
        if(z<=w && forbid%z){p[n]=z;e[n++]=h;}
    }
    if(n<lo)return;
    auto rec=[&](auto&& f,int i,int count,U val,int top,int d1,int d2)->void{
        if(count+n-i<lo)return;
        if(i==n||count==hi){
            if(count>=lo && val>=lower)out.push_back({val,count,top,d1,d2});
            return;
        }
        f(f,i+1,count,val,top,d1,d2);
        int pw=1;
        for(int j=0;j<e[i] && pw<=w/p[i];j++){
            pw*=p[i];f(f,i+1,count+1,val*pw,max(top,pw),min(d1,pw),min(d2,max(d1,pw)));
        }
    };
    rec(rec,0,0,1,1,K,K);
}
struct Left {U v;int l,n,top;};
int main(int argc,char** argv){
    int begin=stoi(argv[1]),end=stoi(argv[2]),seconds=stoi(argv[3]);
    for(int p=2;p<K;p++)if(!sp[p])for(int j=p;j<K;j+=p)if(!sp[j])sp[j]=p;
    for(int i=2;i<K;i++){
        int r=i;
        while(r>1){int p=sp[r],e=0,pw=1;do{r/=p;pw*=p;e++;}while(r%p==0);
            pr[i][nf[i]]=p;ex[i][nf[i]++]=e;big[i]=max(big[i],pw);}
    }
    ifstream in("rows"); int k,t,w,row=0;string sb,sm,sc;
    vector<Opt> left,cache[57][57];
    int stamp[57][57]={},group=0;
    vector<Left> bucket[2800];
    vector<int> used;
    U counts[3][4]={}; auto start=chrono::steady_clock::now();
    for(;in>>k>>t>>w>>sb>>sm>>sc;row++){
        if(row<begin)continue;
        if(row>=end || chrono::duration<double>(chrono::steady_clock::now()-start).count()>seconds)break;
        B base=parse(sb),pmin=parse(sm),pc=parse(sc);
        int nt=nf[t],amin=nt?3:0,amax=nt==1?4:3;
        int cmin=10-nt-amax,cmax=10-nt-amin,gmax=56/k;
        int inv2[57]={};
        for(int l=1;l<=gmax;l++)if(gcd(l,w)==1){
            int h=1;while(h*l%w!=1)++h;inv2[l]=sq(h)%w;
        }
        counts[k][0]++;
        for(int t2=1;t2<=t;t2++){
            if(t%t2||gcd(t/t2,t2)!=1)continue;
            int t1=t/t2,lim=112*t2/(k*w);
            for(int c1=1;c1<=lim;c1++){
                if(gcd(c1,w*t)!=1||big[c1]>w||(k==2&&c1%2==0))continue;
                int clo=max(0,cmin-nf[c1]),chi=cmax-nf[c1];
                if(chi<clo)continue;
                group++; int wc=w*c1;
                U scale=U(wc)*t;
                for(int M=1;M<=min(gmax,lim/c1);M++){
                    if(gcd(M,t2)>1)continue;
                    int Lmax=gmax/M, nmax=min(gmax,lim/(M*c1));
                    U xmax=max(sq(Lmax*t2),sq(nmax*wc)),ymax=max(sq(gmax*t2),sq(M*wc));
                    B den=B(scale)*xmax;
                    if(den*ymax<pmin)continue;
                    U c2lower=U((pmin-1)/den)+1;
                    used.clear(); int minl=100,maxcn=-1,mincn=100;
                    for(int l=1;l<=gmax;l++){
                        int x=M*wc,y=l*t2;
                        if(!inv2[l]||nf[abs(x-y)]+nf[x+y]<clo||
                           U(abs(x-y))*(x+y)<c2lower||gcd(l,c1)>1)continue;
                        opts(x,y,clo,chi,w,scale*M*l*(k==2?2:1),c2lower,left);
                        for(auto o:left){
                            int v=max({o.top,t,big[c1],29});
                            B mn=max(pmin,base*sq(v)*sq(v));
                            if(den*o.v<mn)continue;
                            int key=sq(o.v%w)%w*inv2[l]%w;
                            if(bucket[key].empty())used.push_back(key);
                            bucket[key].push_back({o.v,l,o.n,o.top});
                            minl=min(minl,l);maxcn=max(maxcn,o.n);mincn=min(mincn,o.n);
                        }
                    }
                    if(used.empty())continue;
                    counts[k][1]+=used.size();
                    int need=10-nt-nf[c1];
                    for(int n=1;n<=min(nmax,gmax/minl);n++){
                        if(gcd(n,t)>1)continue;
                        for(int L=1;L<=Lmax;L++){
                            if(!inv2[L]||gcd(L,c1*t1)>1)continue;
                            int x=n*wc,y=L*t2;
                            if(nf[abs(x-y)]+nf[x+y]<need-maxcn)continue;
                            auto &right=cache[n][L];
                            if(stamp[n][L]!=group){
                                stamp[n][L]=group;
                                opts(x,y,amin,amax,w,scale*n*L*(k==2?2:1),1,right);
                            }
                            for(auto o:right){
                                if(o.n+maxcn<need||o.n+mincn>need)continue;
                                if(nt==1&&((o.n==3&&o.first<t)||(o.n==4&&o.first*o.second<t)))continue;
                                if(nt==2&&(o.first<big[t]||o.top<t))continue;
                                U A=o.v;
                                // Both folded differences are divisible by w, so their
                                // complementary factors have congruent squares mod w.
                                int key=sq((A%w)*t1%w)%w*inv2[L]%w;
                                for(auto d:bucket[key]){
                                    if(o.n+d.n!=need || n*d.l>gmax)continue;
                                    U C=d.v; B P=B(scale)*C*A;
                                    if(P>pc||P<pmin)continue;
                                    int v=max({t,29,o.top,d.top,big[c1]});
                                    if(P<base*sq(v)*sq(v)||gcd(A,C)>1)continue;
                                    counts[k][2]++;
                                    U diff=U(n)*wc*C,sum=U(d.l)*A*t;
                                    if(diff>=sum)continue;
                                    U z=U(M)*wc*A*t1,f=U(L)*C*t2;
                                    array<U,4> R={sum-diff,sum+diff,max(z,f)-min(z,f),z+f};
                                    sort(R.begin(),R.end());B step=4*P/k;
                                    if(B(R.back()-R[0])*(R.back()+R[0])>56*step)continue;
                                    bool ok=true;for(int j=1;j<4;j++)if(B(R[j]-R[0])*(R[j]+R[0])%step){ok=false;break;}
                                    if(ok){counts[k][3]++;cout<<"seed "<<text(step);
                                        for(auto r:R)cout<<" "<<r;cout<<endl;}
                                }
                            }
                        }
                    }
                    for(auto key:used)bucket[key].clear();
                }
            }
        }
    }
    cout<<"range "<<begin<<" "<<row<<endl;
    for(k=1;k<=2;k++){cout<<"stats "<<k;for(auto u:counts[k])cout<<" "<<u;cout<<endl;}
}
'''
(td/"s.cpp").write_text(src)
subprocess.run(["g++","-O3","-std=c++17","s.cpp","-o","s"],cwd=td,check=True)
print("rows",len(rows),flush=True)
out=subprocess.check_output(["./s","0",str(len(rows)),"245"],cwd=td,text=True)
(td/"out1").write_text(out)
print(out)
```
