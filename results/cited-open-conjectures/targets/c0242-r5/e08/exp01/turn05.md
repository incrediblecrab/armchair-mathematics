```python
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

src = r'''
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;

using Clock=chrono::steady_clock;
Clock::time_point deadline;
struct W {int b,h;};
struct Row {int p,r; vector<W> w;};
vector<Row> rows;
int mode,t,cap,pw[41];
uint64_t probes=0;

int add(int s,int z,int w,int p) {
    s+=z*w;
    if(s<0)s+=p;
    if(s>=p)s-=p;
    if(s>=p)s-=p;
    return s;
}
int negkey(int b,int h,int p){return (b?p-b:0)*p+(h?p-h:0);}

template<bool second,class F>
void visit(const Row& u,const Row *v,int j,int end,
           int b,int h,int e,int f,int code,F& fn){
    if(j==end){fn(b,h,e,f,code);return;}
    W a=u.w[j], c=second?v->w[j]:W{0,0};
    for(int i=0;i<3;i++){
        int z=i+mode-1;
        visit<second>(u,v,j+1,end,add(b,z,a.b,u.p),add(h,z,a.h,u.p),
                      second?add(e,z,c.b,v->p):0,second?add(f,z,c.h,v->p):0,
                      code*3+i,fn);
    }
}
template<class F> void enumerate(const Row& u,const Row *v,int j,int end,W b,W e,F& fn){
    if(v)visit<true>(u,v,j,end,b.b,b.h,e.b,e.h,0,fn);
    else visit<false>(u,nullptr,j,end,b.b,b.h,0,0,0,fn);
}

struct Tab {
    vector<int> head,link,key,extra;
    vector<uint64_t> present;
    unsigned mask;
    unsigned slot(unsigned k) const {
        unsigned z=k*2654435761u;
        return (z^(z>>16))&mask;
    }
    int first(int k) const {
        if(!present.empty() && !(present[k>>6] & (uint64_t(1)<<(k&63))))return -1;
        return head[slot(k)];
    }
    void build(const Row& u,const Row *v,int a,int end){
        int count=pw[end-a], size=1;
        while(size<count)size*=2;
        mask=size-1;
        head.assign(size,-1);
        link.resize(count); key.resize(count);
        if(count>=50000)present.assign((u.p*u.p+63)/64,0);
        if(v)extra.resize(count);
        auto store=[&](int b,int h,int e,int f,int id){
            int k=b*u.p+h;
            unsigned s=slot(k);
            link[id]=head[s]; head[s]=id; key[id]=k;
            if(v)extra[id]=(e<<13)|f;
            if(!present.empty())present[k>>6]|=uint64_t(1)<<(k&63);
        };
        enumerate(u,v,a,end,{0,0},{0,0},store);
    }
};
void unpack(int code,int d,signed char *dst){
    for(int i=d-1;i>=0;i--){dst[i]=code%3+mode-1;code/=3;}
}
W base(const Row& u,const signed char *a,int len){
    long long b=0,h=0;
    for(int j=0;j<len;j++){
        b+=a[j]*u.w[t+j].b; h+=a[j]*u.w[t+j].h;
    }
    if(mode)for(int j=cap+1;j<=u.r;j++){b+=u.w[j].b;h+=u.w[j].h;}
    return {(int)((b%u.p+u.p)%u.p),(int)((h%u.p+u.p)%u.p)};
}

int solve(){
    cap=mode?4092:4098;
    vector<signed char> A{1};
    if(mode)A.push_back(2);
    int len=1;
    printf("mode=%d t=%d",mode,t);
    for(size_t j=0;j<rows.size();j++){
        const Row &u=rows[j];
        if(u.r<t)continue;
        int old=t+len, end=min(cap,u.r)+1, d=end-old;
        if(d<0 || d>40)abort();
        int count=A.size()/len, l=-1;
        long long best=1LL<<60;
        for(int i=0;i<=d;i++){
            long long lc=1LL*count*pw[i], rc=pw[d-i];
            if(lc<=145000000 && rc<=4782969 && max(lc,rc)<best){
                best=max(lc,rc);l=i;
            }
        }
        if(l<0){printf(" WORK_LIMIT(p=%d,d=%d,states=%d)",u.p,d,count);return -1;}
        const Row *v=nullptr;
        int end2=end;
        long double expected=(long double)count*pw[l]*pw[d-l]/(u.p*u.p);
        if(expected>3000 && end<=cap && j+1<rows.size()){
            int ne=min(cap,rows[j+1].r)+1;
            if(ne-end<=14){v=&rows[j+1];end2=ne;}
        }
        Tab R,S;
        R.build(u,v,old+l,end);
        if(v)S.build(*v,nullptr,end,end2);
        int newlen=end2-t;
        vector<signed char> out;
        uint64_t firstcount=0;
        for(int i=0;i<count;i++){
            const signed char *a=A.data()+i*len;
            W b=base(u,a,len), e=v?base(*v,a,len):W{0,0};
            auto probe=[&](int b0,int h0,int e0,int f0,int left){
                if((++probes & 262143)==0 && Clock::now()>deadline)throw 2;
                int k=negkey(b0,h0,u.p);
                for(int id=R.first(k);id>=0;id=R.link[id]){
                    if(R.key[id]!=k)continue;
                    ++firstcount;
                    auto save=[&](int tail){
                        size_t pos=out.size();
                        if(pos>=(size_t)1500000*newlen)throw 1;
                        out.resize(pos+newlen);
                        signed char *dst=out.data()+pos;
                        copy(a,a+len,dst);
                        unpack(left,l,dst+len);
                        unpack(id,d-l,dst+len+l);
                        if(v)unpack(tail,end2-end,dst+end-t);
                    };
                    if(!v){save(0);continue;}
                    int z=R.extra[id],p=v->p;
                    int k2=negkey(add(e0,1,z>>13,p),add(f0,1,z&8191,p),p);
                    for(int q=S.first(k2);q>=0;q=S.link[q])
                        if(S.key[q]==k2)save(q);
                }
            };
            enumerate(u,v,old,old+l,b,e,probe);
        }
        printf(" %d:%llu",u.p,(unsigned long long)firstcount);
        if(v && firstcount)printf(" %d:%zu",v->p,out.size()/newlen);
        fflush(stdout);
        if(out.empty())return v && firstcount?v->p:u.p;
        if(v)++j;
        A.swap(out);len=newlen;
        if(end2==cap+1)break;
    }
    for(size_t i=0;i<A.size();i+=len){
        printf("\nPARTIAL %d %d ",mode,t);
        for(int k=0;k<len;k++)printf("%d",A[i+k]+1-mode);
    }
    return -3;
}
int main(){
    pw[0]=1;
    for(int i=1;i<=40;i++)pw[i]=(int)min(1000000000LL,3LL*pw[i-1]);
    for(int p=8191;p>4103;p--){
        bool pr=true;for(int f=2;f*f<=p;f++)if(p%f==0){pr=false;break;}
        if(!pr)continue;
        int r=8207-p;
        Row u{p,r,vector<W>(r+1)};
        vector<int> inv(r+1);
        inv[1]=1;
        for(int k=2;k<=r;k++)inv[k]=p-(p/k)*inv[p%k]%p;
        int b=1,s=0,z=0;
        for(int k=0;k<=r;k++){
            if(k)b=(p-(long long)b*(r+1-k)%p*inv[k]%p)%p;
            int h=(long long)b*k%p*(r-k)%p*inv[r]%p*inv[r-1]%p;
            u.w[k]={b,h};s+=b;z+=h;
        }
        if(s%p || z%p)abort();
        rows.push_back(std::move(u));
    }
    deadline=Clock::now()+chrono::seconds(240);
    while(scanf("%d%d",&mode,&t)==2){
        if(Clock::now()>deadline){printf("unstarted %d %d\n",mode,t);continue;}
        int ret;
        try{ret=solve();}
        catch(int reason){ret=-10-reason;}
        printf(" result=%d\n",ret);fflush(stdout);
    }
}
'''
cases = [(0,28),(1,56),(1,199),(1,215),(1,419),(1,925),
         (0,3348),(0,3347),(0,2586),(0,2585)]
with TemporaryDirectory() as tmp:
    exe = str(Path(tmp) / "rigidity")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-O3","-std=c++17","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    r = subprocess.run([exe], input="".join(f"{m} {t}\n" for m,t in cases),
                       text=True, capture_output=True, timeout=265)
print(r.stdout,flush=True)
r.check_returncode()
assert "mode=0 t=28 8179:0 result=8179" in r.stdout
assert "mode=1 t=56 8147:0 result=8147" in r.stdout
if "PARTIAL" in r.stdout:
    from itertools import product
    n = 8207
    B = [1]
    for k in range(1,4104):
        B.append(-B[-1]*(n+1-k)//k)
    H = [b*k*(n-k)//(n*(n-1)) for k,b in enumerate(B)]
    checked = 0
    for line in r.stdout.splitlines():
        if not line.startswith("PARTIAL "):
            continue
        _, mode, t, word = line.split()[:4]
        mode,t = int(mode),int(t)
        cap = (4098,4092)[mode]
        a = [mode]*t + [(1 if mode else -1)*(1-int(ch)) for ch in word]
        assert len(a)<=cap+1 and cap+1-len(a)<=2
        for tail in product((-1,0,1), repeat=cap+1-len(a)):
            full=a+list(tail)+[0]*(4103-cap)
            dots=tuple(sum(x*y for x,y in zip(full,w)) for w in (B,H))
            checked+=1
            if dots==(0,0):
                print("INTEGER HIT",mode,t,full)
    print("complete integer vectors tested:",checked)
```
