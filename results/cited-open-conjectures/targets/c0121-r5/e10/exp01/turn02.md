```python
from pathlib import Path
import subprocess, sys, time
work = Path("/tmp/nonagon_bxm2qy9h")
sys.path.insert(0, str(work))
import nonagon as g

for it,T in enumerate(g.reps):
    B,S,H,m = g.height_chart(T)
    E,ok = g.masks(T)
    ears = set(range(9))-set(v for e in T for v in e)
    def pack(h): return sum(t << (3*i) for i,t in enumerate(h))
    lines = [" ".join(map(str,h)) for h in S]
    for e,mask in zip(E,ok):
        A=H[e]
        earbits=sum(1<<v for v in e if v in ears)
        width=sum(1<<i for i in range(6) if any(h[i] for h in A))
        lines.append(" ".join(map(str,[mask,earbits,width,len(A)]+[n for h,w in A.items() for n in (pack(h),w)])))
    (work/f"in{it}").write_text("\n".join(lines)+"\n")

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
using Wide=__uint128_t;
constexpr int K=1<<18, pad=K/7+4;
constexpr int stride(int i){return 1<<(3*i);}
struct Poly {
    vector<unsigned> buf;
    vector<int> supp;
    Poly():buf(K+2*pad){}
    unsigned* data(){return buf.data()+pad;}
    void clear(){for(int p:supp)data()[p]=0;supp.clear();}
} P[7];
int delta[6][6], step[6], ok[21], ears[21], widths[21], path_[6], ec[9];
unsigned char room[6][K];
vector<pair<int,unsigned>> A[21];
struct Best {
    U n=0,d=1;
    unsigned l=0,c=0,r=0;
    int j=-1,h=0;
    array<int,6> path{};
};
struct Stats{U cases=0,terms=0,rows=0,triples=0,equal=0;Best best;} st[7];
void fail(const char* type,int d,int j,int h){
    cout<<"FAIL "<<type<<" depth "<<d<<" factors";
    for(int k=0;k<d;k++)cout<<" "<<path_[k];
    cout<<" dir "<<j<<" height "<<h<<endl;
    exit(2);
}
void consider(Best& b,unsigned l,unsigned c,unsigned r,int j,int h){
    U n=U(l)*r,d=U(c)*c;
    if(Wide(n)*b.d>Wide(d)*b.n){
        b.n=n;b.d=d;b.l=l;b.c=c;b.r=r;b.j=j;b.h=h;
    }
}
void printBest(const Best& b,int d){
    cout<<b.j<<" "<<b.h<<" "<<b.l<<" "<<b.c<<" "<<b.r;
    for(int k=0;k<d;k++)cout<<" "<<b.path[k];
}
void scan(int d,const array<int,6>& bound){
    auto& p=P[d];auto a=p.data();auto& s=st[d];
    s.cases++;s.terms+=p.supp.size();
    Best cand;
    for(int j=0;j<6;j++){
        int w=d;
        for(int i=0;i<6;i++)if(delta[j][i])w=min(w,bound[i]);
        if(w==0){s.rows+=p.supp.size();continue;}
        int v=step[j];
        for(int h:p.supp){
            if(a[h-v])continue;
            s.rows++;
            if(w==1)continue;
            bool ended=false,desc=false;
            unsigned x=0,y=a[h];
            int limit=min(w,int(room[j][h]));
            for(int t=1,k=h+v;t<=limit;t++,k+=v){
                unsigned z=a[k];
                if(!z){ended=true;continue;}
                if(ended)fail("gap",d,j,k);
                if(desc && y<z)fail("valley",d,j,k);
                if(y>z)desc=true;
                if(x){
                    U lr=U(x)*z,cc=U(y)*y;
                    if(lr>cc)fail("det",d,j,k-v);
                    s.triples++;s.equal+=(lr==cc);
                    consider(cand,x,y,z,j,k-v);
                }
                x=y;y=z;
            }
        }
    }
    if(!cand.n)return;
    copy(path_,path_+d,cand.path.begin());
    if(Wide(cand.n)*s.best.d>Wide(cand.d)*s.best.n)s.best=cand;
    int ev=0;
    for(int v=0;v<9;v++)if(ec[v]>=3)ev|=1<<v;
    if(ev){cout<<"E "<<d<<" "<<ev<<" ";printBest(cand,d);cout<<"\n";}
}
void visit(int mask,int d,const array<int,6>& bound){
    scan(d,bound);
    if(d==6)return;
    const auto& src=P[d].supp;
    auto a=P[d].data();auto& dst=P[d+1];auto b=dst.data();
    while(mask){
        int i=__builtin_ctz(unsigned(mask));
        int avail=mask&ok[i];
        mask&=mask-1;
        for(auto [shift,scale]:A[i])for(int h:src){
            int k=h+shift;
            if(!b[k])dst.supp.push_back(k);
            b[k]+=scale*a[h];
        }
        array<int,6> nb=bound;
        for(int t=0;t<6;t++)nb[t]+=(widths[i]>>t)&1;
        int ebit=(d==0 || path_[d-1]!=i)?ears[i]:0;
        for(int bits=ebit;bits;bits&=bits-1)ec[__builtin_ctz(unsigned(bits))]++;
        path_[d]=i;visit(avail,d+1,nb);
        for(int bits=ebit;bits;bits&=bits-1)ec[__builtin_ctz(unsigned(bits))]--;
        dst.clear();
    }
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    for(int j=0;j<6;j++){
        for(int i=0;i<6;i++){cin>>delta[j][i];step[j]+=stride(i)*delta[j][i];}
        for(int h=0;h<K;h++){
            int n=6;
            for(int i=0;i<6;i++){
                int t=(h>>(3*i))&7;
                if(delta[j][i]==1)n=min(n,6-t);
                if(delta[j][i]==-1)n=min(n,t);
            }
            room[j][h]=max(0,n);
        }
    }
    for(int i=0;i<21;i++){
        int n;cin>>ok[i]>>ears[i]>>widths[i]>>n;
        for(int k=0;k<n;k++){int h;unsigned c;cin>>h>>c;A[i].push_back({h,c});}
    }
    assert(cin);
    P[0].data()[0]=1;P[0].supp={0};
    visit((1<<21)-1,0,{});
    for(int d=0;d<=6;d++){
        auto& s=st[d];
        cout<<"S "<<d<<" "<<s.cases<<" "<<s.terms<<" "<<s.rows<<" "<<s.triples<<" "<<s.equal<<" ";
        printBest(s.best,d);cout<<"\n";
    }
}
'''
(work/"baseline.cpp").write_text(cpp)
subprocess.run(["g++","-O3","-std=c++17",str(work/"baseline.cpp"),"-o",str(work/"baseline")],check=True)
runner=r'''
from pathlib import Path
import sys,time,subprocess
work=Path("/tmp/nonagon_bxm2qy9h")
sys.path.insert(0,str(work))
import nonagon as g
start=time.monotonic()
for it,T in enumerate(g.reps):
    out=work/f"out{it}"
    if out.exists() and any(x.startswith("S 6 ") for x in out.read_text().splitlines()):continue
    if time.monotonic()-start>190:break
    with (work/f"in{it}").open() as fi,out.open("w") as fo:
        r=subprocess.run([str(work/"baseline")],stdin=fi,stdout=fo,timeout=85)
    rows=out.read_text().splitlines()
    if r.returncode:
        print(it,rows[-1],flush=True);break
    stats=[list(map(int,x.split()[1:])) for x in rows if x.startswith("S ")]
    assert sum(r[1] for r in stats)==g.counts(T)
    print(it,"cases",sum(r[1] for r in stats),"triples",sum(r[4] for r in stats),
          "eligible",sum(x.startswith("E ") for x in rows),"elapsed",round(time.monotonic()-start,1),flush=True)
'''
(work/"runbase.py").write_text(runner)
exec(runner)
```
