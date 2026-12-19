```python
from pathlib import Path
from tempfile import mkdtemp
from subprocess import run, TimeoutExpired
from time import monotonic
from math import log
from sympy import primerange

work = Path(mkdtemp(prefix="sieve8198_", dir=".")).resolve()
print("work:", str(work), flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;
using LL=long long;
constexpr int N=8198, CH=6, RAD=729;
struct V { int x,y; };
int pw[18];
struct Part { int start,len; vector<vector<V>> chunks; };
struct Stage {
    int p,start,d,left,sh; U mask;
    vector<int>a,b;
    vector<U> off,items;
    vector<Part> prev;
    LL hits=0;
};
vector<Stage>S;
vector<U> path;
vector<array<int,13>> outer;
vector<array<int,6>> middle;
int base,finish;
LL accepted=0,zeroes=0;
int plusp(int x,int y,int p){int z=x+y;return z>=p?z-p:z;}
template<class Fn> void gen(const Stage&s,int lo,int k,int x,int y,U code,Fn &fn){
    if(k<lo){fn(code,x,y);return;}
    gen(s,lo,k-1,x,y,code,fn);
    x=plusp(x,s.a[k],s.p);y=plusp(y,s.b[k],s.p);code+=pw[k-lo];
    gen(s,lo,k-1,x,y,code,fn);
    gen(s,lo,k-1,plusp(x,s.a[k],s.p),plusp(y,s.b[k],s.p),code+pw[k-lo],fn);
}
int get(int k){
    if(k<=base)return 0;
    for(int t=0;t<int(S.size());++t){
        auto &s=S[t];
        if(k>s.d)continue;
        int j=k-s.start,side=(j>=s.left);
        return (path[2*t+side]/pw[j-(side?s.left:0)])%3;
    }
    assert(false);return 0;
}
bool strides(){
    for(int i=0;i<4;i++){int k=1171*i;if(k+1<=finish&&get(k)!=get(k+1))return false;}
    bool ok=false;
    for(auto &m:middle){
        bool match=true;
        for(int i=0;i<6;i++){int k=683*i+1;if(k<=finish&&get(k)!=m[i]){match=false;break;}}
        if(match){ok=true;break;}
    }
    if(!ok)return false;
    for(auto &m:outer){
        bool match=true;
        for(int i=0;i<13;i++){int k=min(683*i,N-683*i);if(k<=finish&&get(k)!=m[i]){match=false;break;}}
        if(match)return true;
    }
    return false;
}
void visit(int t){
    if(t==int(S.size())){
        if(strides()){
            ++accepted;
            bool z=all_of(path.begin(),path.end(),[](U v){return v==0;});
            zeroes+=z;
            if(!z&&accepted<=3){cout<<" example";for(int k=base+1;k<=finish;k++)if(get(k))cout<<" "<<k<<":"<<get(k);cout<<"\n";}
        }
        return;
    }
    auto &s=S[t];int x=0,y=0;
    for(int j=0;j<2*t;j++){
        U z=path[j];
        for(auto &tab:s.prev[j].chunks){
            if(!z)break;
            auto v=tab[z%RAD];x+=v.x;y+=v.y;z/=RAD;
        }
    }
    x%=s.p;y%=s.p;
    auto match=[&](U rc,int u,int v){
        int key=(u?s.p-u:0)*s.p+(v?s.p-v:0);
        U b=U(key)>>s.sh,tag=U(key)&s.mask;
        for(U j=s.off[b];j<s.off[b+1];j++){
            U a=s.items[j];
            if((a&s.mask)!=tag)continue;
            path[2*t]=a>>s.sh;path[2*t+1]=rc;
            ++s.hits;visit(t+1);
        }
    };
    gen(s,s.start+s.left,s.d,x,y,0,match);
}
int main(){
    pw[0]=1;for(int i=1;i<18;i++)pw[i]=3*pw[i-1];
    vector<array<int,13>> masks;
    int w[]={1,-12,66,-220,495,-792,924,-792,495,-220,66,-12,1};
    for(int m=0;m<8192;m+=2)if(!(m>>12)){
        array<int,13>a{};int sum=0;
        for(int i=0;i<13;i++){a[i]=(m>>i)&1;sum+=a[i]*w[i];}
        if(sum%683==0)masks.push_back(a);
    }
    assert(masks.size()==17);
    for(auto &a:masks){
        if(!a[6]){array<int,6>h{};for(int i=0;i<6;i++)h[i]=a[i]+a[12-i];middle.push_back(h);}
        for(auto &b:masks){array<int,13>h{};for(int i=0;i<13;i++)h[i]=a[i]+b[12-i];outer.push_back(h);}
    }
    sort(outer.begin(),outer.end());outer.erase(unique(outer.begin(),outer.end()),outer.end());
    sort(middle.begin(),middle.end());middle.erase(unique(middle.begin(),middle.end()),middle.end());
    assert(outer.size()==98&&middle.size()==2);
    int h,p,l;cin>>base;h=base;
    while(cin>>p>>l){
        Stage s{};s.p=p;s.start=h+1;s.d=N-p;s.left=l;int g=s.d-h;
        assert(l>=0&&l<=16&&g>=l&&g-l<=17);
        vector<int>inv(s.d+1);inv[1]=1;
        s.a.resize(s.d+1);s.b.resize(s.d+1);s.a[0]=1;
        for(int k=0;k<=s.d;k++){
            if(k>1)inv[k]=p-int(LL(p/k)*inv[p%k]%p);
            if(k)s.a[k]=int(-LL(s.a[k-1])*(s.d-k+1)*inv[k]%p+p)%p;
            int j=s.d-2*k;s.b[k]=LL(s.a[k])*j*j%p;
        }
        for(auto &q:S)for(int side=0;side<2;side++){
            Part e{};e.start=q.start+side*q.left;e.len=side?q.d+1-e.start:q.left;
            for(int j=0;j<e.len;j+=CH){
                int z=min(CH,e.len-j);vector<V>tab(pw[z]);int k=e.start+j;
                for(int v=0;v<z;v++)for(int i=0;i<pw[v];i++){
                    auto a=tab[i];
                    for(int t=1;t<=2;t++){a={plusp(a.x,s.a[k+v],p),plusp(a.y,s.b[k+v],p)};tab[t*pw[v]+i]=a;}
                }
                e.chunks.push_back(move(tab));
            }
            s.prev.push_back(move(e));
        }
        U size=pw[l],space=p*p;
        while((space>>s.sh)>max(1u,size/2))++s.sh;
        s.mask=(1u<<s.sh)-1;
        assert((uint64_t(size-1)<<s.sh)+s.mask<=UINT32_MAX);
        U B=((space-1)>>s.sh)+1;
        s.off.assign(B+1,0);s.items.resize(size);
        auto count=[&](U,int x,int y){++s.off[U(x*p+y)>>s.sh];};
        gen(s,s.start,s.start+l-1,0,0,0,count);
        U sum=0;for(U i=0;i<B;i++){sum+=s.off[i];s.off[i]=sum;}s.off[B]=sum;
        assert(sum==size);
        auto fill=[&](U code,int x,int y){U key=x*p+y;s.items[--s.off[key>>s.sh]]=(code<<s.sh)|(key&s.mask);};
        gen(s,s.start,s.start+l-1,0,0,0,fill);
        S.push_back(move(s));h=N-p;
    }
    finish=h;path.resize(S.size()*2);visit(0);
    cout<<"counts";for(auto &s:S)cout<<" "<<s.p<<":"<<s.hits;
    cout<<"\naccepted "<<accepted<<" zero "<<zeroes<<"\n";
}
'''
(work/"exact.cpp").write_text(src)
run(["g++","-std=c++17","-O3","-o",str(work/"exact"),str(work/"exact.cpp")],check=True)
driver = r'''
from pathlib import Path
from subprocess import run,TimeoutExpired
from time import monotonic
from math import log
from sympy import primerange
P = list(reversed(list(primerange(4100,8192))))
def go(work,start,limit=245,stop=4111):
    i=P.index(start);tic=monotonic();records=[]
    while i<len(P)-1 and P[i]>stop:
        st=i;pars=[];estimate=1.
        while True:
            p=P[i+1];g=P[i]-p
            l=max(g-17,min(16,g,round((g+log(estimate,3))/2)))
            pars.append((p,l))
            estimate=1+estimate*3**g/p**2;i+=1
            if estimate>1.003 and i<len(P)-1:continue
            rem=limit-(monotonic()-tic)
            if rem<=1:
                print("resume at zero prefix prime",P[st],flush=True);return
            arg=str(8198-P[st])+"\n"+"".join(f"{p} {l}\n" for p,l in pars)
            try:
                ans=run([str(work/"exact")],input=arg,text=True,capture_output=True,check=True,timeout=rem).stdout
            except TimeoutExpired:
                print("timeout, resume at zero prefix prime",P[st],"group",pars,flush=True);return
            assert ans.rstrip().endswith("zero 1"),ans
            if ans.rstrip().endswith("accepted 1 zero 1"):
                records.append(ans.strip())
                if len(pars)>1 or len(records)%20==0 or i==len(P)-1:
                    print("zero ->",ans.splitlines()[-2], "elapsed",round(monotonic()-tic,1),flush=True)
                break
            print("extend",P[st],ans[-400:],flush=True)
            if i==len(P)-1:
                print("nonzero FINAL prefixes; center not tested");return
            estimate=int(ans.splitlines()[-1].split()[1])
    print("exhausted groups:",len(records),"last zero prime",P[i],"through weight",8198-P[i],flush=True)
'''
(work/"driver.py").write_text(driver)
exec(driver)
go(work,7993,245)
```
