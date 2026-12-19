```python
from math import isqrt, prod
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
from sympy import integer_nthroot

src = r'''
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using I = long long;
using Z = __int128_t;
struct Fact { int n=0, p[8]{}, e[8]{}; };
struct Weight { int v,p; };
struct Block { int p,lo,hi; };
struct Choice { I v; int gap; bool unit; };
vector<Fact> fac;
vector<Weight> weights;
set<tuple<I,I,I>> seeds;
int K,H,kap,t,w,bt,bw,best;
I cap,wt,tasks,tests,coexist,windows;

void init(int limit){
    vector<int> sp(limit+1);
    fac.resize(limit+1);
    weights.push_back({1,2});
    for(int i=2;i<=limit;i++){
        if(!sp[i]){
            for(int j=i;j<=limit;j+=i) if(!sp[j]) sp[j]=i;
            for(I v=i;v<=limit;v*=i) weights.push_back({int(v),i});
        }
        int p=sp[i], j=i, e=0;
        while(j%p==0) j/=p,++e;
        fac[i]=fac[j];
        int u=fac[i].n++;
        assert(u<8);
        fac[i].p[u]=p; fac[i].e[u]=e;
    }
    sort(weights.begin(),weights.end(),[](Weight a,Weight b){return a.v<b.v;});
}

I minprod(int cnt,int lower){
    if(!cnt) return 1;
    int seen[10],n=0;
    I v=1;
    auto it=lower_bound(weights.begin(),weights.end(),lower,
                        [](Weight a,int b){return a.v<b;});
    for(;it!=weights.end() && it->v<w;++it){
        if(it->p==bt || it->p==bw || (kap==2 && it->p==2 && it->v!=1)) continue;
        if(find(seen,seen+n,it->p)!=seen+n) continue;
        seen[n++]=it->p;
        if(v>cap/it->v) return cap+1;
        v*=it->v;
        if(n==cnt) return v;
    }
    return cap+1;
}

void dfs(const Block *bb,int len,int pos,int need,I val,I lim,bool unit,
         int gap,vector<Choice>& out){
    if(!need){out.push_back({val,gap,unit});return;}
    for(int i=pos;i<=len-need;i++){
        auto [p,lo,hi]=bb[i];
        for(I x=lo;x<=hi && val<=lim/x;x*=p)
            dfs(bb,len,i+1,need-1,val*x,lim,unit || x==1,gap,out);
    }
}

void choices(int s,int left,int right,int lower,int cnt,I lim,int gap,
             vector<Choice>& out){
    if(!left || lim<1) return;
    if(!cnt){out.push_back({1,gap,false});return;}
    int pp[24],ee[24],len=0;
    bool unitok=lower==1 && bw!=2 && bt!=2;
    if(unitok){pp[0]=2;ee[0]=0;len=1;}
    auto add=[&](int arg,int mult){
        auto &f=fac[arg];
        for(int i=0;i<f.n;i++){
            int p=f.p[i];
            if(p>=w || p==bw || p==bt || (p==2 && kap==2)) continue;
            int j=0;
            while(j<len && pp[j]!=p) ++j;
            if(j==len){pp[len]=p;ee[len++]=0;}
            ee[j]+=f.e[i]*mult;
        }
    };
    add(s,2);add(left,1);add(right,1);
    if(len<cnt) return;
    Block bb[24]; int n=0;
    for(int i=0;i<len;i++){
        int p=pp[i],hi=1;
        for(int j=0;j<ee[i] && hi<=(w-1)/p;j++) hi*=p;
        I lo=(p==2 && unitok)?1:p;
        while(lo<lower && lo<=hi) lo*=p;
        if(lo<=hi) bb[n++]={p,int(lo),hi};
    }
    if(n>=cnt) dfs(bb,n,0,cnt,1,lim,false,gap,out);
}

I root(Z x){
    I v=(I)sqrtl((long double)x);
    while((Z)v*v>x) --v;
    while((Z)(v+1)*(v+1)<=x) ++v;
    return v;
}

void record(I q,I low,I high){
    ++coexist;
    if(!seeds.emplace(q,low,high).second) return;
    Z L=(Z)low*low, diff=(Z)high*high-L;
    assert(diff%q==0 && diff<=Z(H)*q);
    int span=int(diff/q);
    vector<int> hit(2*H+1);
    for(int off=span-H;off<=H;off++){
        Z x=L+Z(off)*q;
        if(x<0) continue;
        I v=root(x);
        hit[off+H]=(Z(v)*v==x);
    }
    for(int start=span-H;start<=0;start++){
        ++windows;
        int n=accumulate(hit.begin()+H+start,hit.begin()+2*H+start+1,0);
        if(n>best){
            best=n;
            cout<<(n>=K?"WIN":"BEST")<<" "<<q<<" "<<low<<" "<<start<<" "<<n;
            for(int i=0;i<=H;i++) if(hit[H+start+i]) cout<<" "<<i;
            cout<<endl;
            if(n>=K) exit(0);
        }
    }
}

void run_split(int ac,int cc,int lower){
    I acmin=minprod(ac,lower),ccmin=minprod(cc,1);
    I sidecap=cap/(I(t)*w);
    if(acmin>sidecap/ccmin) return;
    ++wt;
    int lim=2*H*t/(kap*w);
    vector<Choice> as,cs;
    for(int ell=1;ell<=lim;ell++){
        int J=kap*ell*w;
        as.clear();
        // D=b*w*C*n, S=b*A*t*j. Primitivity gives gcd(n,A*t)=1.
        for(int g=1;g<=H;g++)
            choices(1,abs(t*g-J),t*g+J,lower,ac,sidecap/ccmin,g,as);
        if(as.empty()) continue;
        I amin=as[0].v,amax=amin;
        for(auto a:as){amin=min(amin,a.v);amax=max(amax,a.v);}
        for(int n=1;n<=ell;n++){
            if(ell%n || gcd(n,t)!=1) continue;
            int m=ell/n;
            ++tasks;
            for(int j=1;kap*n*j<=H;j++){
                if(gcd(j,w)!=1) continue;
                int h=kap*n*j;
                I clim=min(sidecap/amin,(amax*t*j-1)/(I(w)*n));
                if(clim<ccmin) continue;
                cs.clear();
                choices(m,abs(t*h-J),t*h+J,1,cc,clim,h,cs);
                for(auto c:cs){
                    if(gcd(c.v,I(j))!=1) continue;
                    for(auto a:as){
                        if(a.v>sidecap/c.v || gcd(a.v,c.v)!=1 ||
                           gcd(a.v,I(n))!=1) continue;
                        if((a.unit && (c.unit || !(c.v&1))) ||
                           (c.unit && !(a.v&1))) continue;
                        bool unit=(bt==2 && t==1) || a.unit || c.unit;
                        if(kap==2 && !unit) continue;
                        I P=I(w)*t*a.v*c.v;
                        int b=(unit || !(P&1))?2:1;
                        I q=I(b*b)*P/kap;
                        I D=I(b)*w*c.v*n, S=I(b)*a.v*t*j;
                        if(D>=S || ((D^S)&1)) continue;
                        I z=I(b)*w*a.v*m, gq=I(a.gap)*q;
                        if(gq%z) continue;
                        I other=gq/z;
                        if(other==z || ((other^z)&1)) continue;
                        ++tests;
                        I x=(S-D)/2,y=(S+D)/2;
                        I u=llabs(other-z)/2,v=(other+z)/2;
                        I low=min(x,u),high=max(y,v);
                        if(Z(high-low)*(high+low)>Z(H)*q || gcd(x,q)!=1 ||
                           Z(x-u)*(x+u)%q!=0) continue;
                        record(q,low,high);
                    }
                }
            }
        }
    }
}

int main(int argc,char**argv){
    K=atoi(argv[1]); H=atoi(argv[2]); kap=atoi(argv[3]);
    cap=atoll(argv[4]); int tm=atoi(argv[5]);
    init(3*H*tm+1);
    for(int tag=0;tag<=tm;tag++){
        t=max(1,tag);
        if((tag<=1 || fac[t].n==1)){
            bt=tag==0?0:tag==1?2:fac[t].p[0];
            if(!(kap==2 && bt==2 && t>1)){
                for(auto W:weights){
                    w=W.v;bw=W.p;
                    if(w>2*H*t/kap) break;
                    if(tag && I(w)>cap/1155/t/t/t/t) break;
                    if(w<=t || bw==bt || (kap==2 && bw==2)) continue;
                    if(tag) run_split(3,5,t);
                    else for(int a=0;a<=3;a++) run_split(a,9-a,1);
                }
            }
        }
        if(tag==0 || tag==8 || tag==tm)
            cout<<"THROUGH "<<tag<<" "<<wt<<" "<<tasks<<" "<<tests<<" "
                <<coexist<<" "<<seeds.size()<<" "<<windows<<" "<<best<<endl;
    }
}
'''

prefix = {
    (13,1):(768,5849,22889,0,0,0,0), (13,2):(233,1170,152,0,0,0,0),
    (14,1):(925,7934,77318,1,1,9,4), (14,2):(282,1642,620,0,0,0,0),
}

with TemporaryDirectory(prefix="ten_factor_", dir=".") as tmp:
    path = Path(tmp).resolve()
    (path/"sieve.cpp").write_text(src)
    exe = path/"sieve"
    subprocess.run(["g++","-std=c++17","-O3","-o",str(exe),str(path/"sieve.cpp")],
                   check=True)
    for k,H,kap in [(14,69,2),(13,56,2),(14,69,1),(13,56,1)]:
        r,den = k-11,128
        num = isqrt(den**2*(k-1)*(k-r)//r)+1-den
        assert (num+den)**2*r >= den**2*(k-1)*(k-r)
        cap = int(integer_nthroot(H**den*(2*H//kap)**num//kap**den, den)[0])
        tm = int(integer_nthroot(cap//prod([1,3,5,7,11]),5)[0])
        started = monotonic()
        print(f"k={k} H={H} kappa={kap} cap={cap} tmax={tm}",flush=True)
        print("THROUGH tag wt_splits nonemptyA_mn integral_tests coexist distinct_seeds windows best",
              flush=True)
        complete = win = False
        with subprocess.Popen([str(exe),*map(str,(k,H,kap,cap,tm))],
                              stdout=subprocess.PIPE,text=True) as p:
            for line in p.stdout:
                print(line.rstrip(),flush=True)
                name,*data = line.split()
                if name in ("BEST","WIN"):
                    q,low,start,n,*inds = map(int,data)
                    a = low**2+start*q
                    exact = [i for i in range(H+1)
                             if (v:=a+i*q)>=0 and isqrt(v)**2==v]
                    assert inds==exact and len(exact)==n
                    print(f"verified N={H+1} a={a} q={q} indices={exact}",flush=True)
                    win |= name=="WIN"
                else:
                    tag,*counts = map(int,data)
                    if tag==8: assert tuple(counts)==prefix[k,kap]
                    if tag==tm: complete=True
            assert p.wait()==0
        assert complete or win
        print("seconds",round(monotonic()-started,2),flush=True)
        if win: break
```
