```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil, math, time

# Decide the same SAT existence question by a second, exhaustive method.
# For fixed first m Gray bits W, a rotation can beat x only if its m-prefix
# beats W or ties W. A prefix automaton handles the first case; tied words
# get a full rotation check. Summarize subtrees of consecutive ranks.
src = r'''
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
using U=uint64_t;
U gray(U r){return r^(r>>1);}
U rankof(U x){x^=x>>1;x^=x>>2;x^=x>>4;x^=x>>8;x^=x>>16;return x^(x>>32);}
bool nonunit(U a,U b){U v=gray(a^b);return (v&(v-1))!=0;}
struct S {U count=0,lo=0,hi=0; bool ties=false,bad=false;};
struct Step {int q;bool tie;};
struct Search {
    int n,m,h,p,w,wb[32],rb[32],failure[33];
    Step go[32][2];
    S tab[40][32][2];
    U mask,tot=0,last=0,first=0,groups=0,examined=0;
    U nonunits=0,primitive=0,fail=0,periods[64]={},ds[64]={};
    bool dump;
    Search(int n_,int m_,bool d):n(n_),m(m_),h(n-m),mask((U(1)<<n)-1),dump(d){}
    U rot(U x){return ((x<<1)&mask)|(x>>(n-1));}
    bool canonical(U r){
        U x=gray(r),y=rot(x);
        while(y!=x){
            if((y>>h)==unsigned(w) && rankof(y)<r)return false;
            y=rot(y);
        }
        return true;
    }
    void emit(U lo,U hi,U count){
        if(!tot)first=lo;
        if(tot&&nonunit(last,lo)){
            U x=gray(last),z=gray(lo),y=x;
            int per=0,d=n;
            do{d=min(d,__builtin_popcountll(y^z));y=rot(y);++per;}while(y!=x);
            ++nonunits;++periods[n/per];++ds[d];
            if(per==n){
                ++primitive;
                if(d!=1){
                    ++fail;
                    if(fail<=10)cout<<"WITNESS n="<<n<<" r="<<last<<" s="<<lo
                                      <<" precursor_ordinal_in_D="<<tot<<" min_dist="<<d<<endl;
                }
            }
        }
        last=hi;tot+=count;
    }
    bool setup(){
        w=int(gray(p));
        for(int i=0;i<m;i++){wb[i]=(w>>(m-1-i))&1;rb[i]=(p>>(m-1-i))&1;}
        // Discard cylinders whose fixed prefix already exhibits a smaller rotation.
        for(int j=1;j<m;j++){
            unsigned sm=(1u<<(m-j))-1;
            if(((unsigned(p)&sm)^(rb[j-1]?sm:0))<unsigned(p>>j))return false;
        }
        failure[0]=failure[1]=0;
        for(int k=1;k<m;k++){
            int a=failure[k];
            while(a&&wb[a]!=wb[k])a=failure[a];
            failure[k+1]=a+(wb[a]==wb[k]);
        }
        for(int q=0;q<m;q++)for(int b=0;b<2;b++){
            int a=q,match=0;bool dead=false;
            for(;;){
                if(b==wb[a])match=max(match,a+1);
                else if(rb[a]){dead=true;break;}
                if(a==0)break;
                a=failure[a];
            }
            go[q][b]={dead?-1:(match==m?failure[m]:match),!dead&&match==m};
        }
        return true;
    }
    int build(){
        int start=0;
        // Don't compare orientation zero against itself.
        for(int i=1;i<m;i++){start=go[start][wb[i]].q;if(start<0)return -1;}
        for(int q=0;q<m;q++){
            int a=q;bool tie=false;
            for(int j=0;j<m-1&&a>=0;j++){
                Step t=go[a][wb[j]];
                tie|=t.tie;a=t.q;
            }
            for(int prev=0;prev<2;prev++)tab[0][q][prev]={U(a>=0),0,0,tie&&a>=0,false};
        }
        for(int d=1;d<=h;d++)for(int q=0;q<m;q++)for(int prev=0;prev<2;prev++){
            S v;
            for(int b=0;b<2;b++){
                int gb=b^prev;
                // Every nonconstant first word ends in 1: it starts at the
                // beginning of a longest zero run. This excludes 0^n too.
                if(d==1&&!gb)continue;
                Step t=go[q][gb];if(t.q<0)continue;
                S c=tab[d-1][t.q][b];if(!c.count)continue;
                U off=U(b)<<(d-1);
                if(v.count)v.bad|=nonunit(v.hi,c.lo|off);else v.lo=c.lo|off;
                v.hi=c.hi|off;v.count+=c.count;v.ties|=t.tie||c.ties;v.bad|=c.bad;
            }
            tab[d][q][prev]=v;
        }
        return start;
    }
    void visit(int d,int q,int prev,U pref,bool tie){
        const S &v=tab[d][q][prev];
        if(!v.count)return;
        if(!dump&&!tie&&!v.ties&&!v.bad){
            emit(pref|v.lo,pref|v.hi,v.count);return;
        }
        if(d==0){
            if(tie||v.ties){++examined;if(!canonical(pref))return;}
            if(dump)cout<<"rank "<<pref<<"\n";
            emit(pref,pref,1);return;
        }
        for(int b=0;b<2;b++){
            int gb=b^prev;if(d==1&&!gb)continue;
            Step t=go[q][gb];
            if(t.q>=0)visit(d-1,t.q,b,pref|(U(b)<<(d-1)),tie||t.tie);
        }
    }
    void run(){
        auto t=chrono::steady_clock::now();
        for(p=0;p<(1<<(m-1));p++){
            if(!setup())continue;
            int q=build();if(q<0)continue;
            U old=tot;
            visit(h,q,p&1,U(p)<<h,false);
            groups+=tot!=old;
        }
        cout<<"RESULT n="<<n<<" m="<<m<<" D="<<tot<<" first="<<first<<" last="<<last
            <<" occupied="<<groups<<" tied_leaves_checked="<<examined
            <<" first_word_nonunit="<<nonunits<<" primitive_first_word_nonunit="<<primitive
            <<" primitive_graph_failures="<<fail<<" exponent_hist=";
        for(int i=1;i<=n;i++)if(periods[i])cout<<i<<":"<<periods[i]<<",";
        cout<<" min_dist_hist=";
        for(int i=1;i<=n;i++)if(ds[i])cout<<i<<":"<<ds[i]<<",";
        cout<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
    }
};
int main(int argc,char**argv){
    Search s(atoi(argv[1]),atoi(argv[2]),argc>3);s.run();
}
'''

def direct(n):
    def rk(x):
        r=0
        while x:
            r ^= x
            x >>= 1
        return r
    M=(1<<n)-1
    def canon(r):
        x=r^(r>>1)
        return all(rk(((x<<j)&M)|(x>>(n-j)))>=r for j in range(1,n))
    return [r for r in range(1,1<<(n-1)) if canon(r)]

with TemporaryDirectory() as td:
    path=Path(td)
    (path/"search.cpp").write_text(src)
    exe=str(path/"search")
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",str(path/"search.cpp"),"-o",exe],check=True)
    for n,m in [(9,4),(12,6),(15,7),(16,8)]:
        out=subprocess.check_output([exe,str(n),str(m),"dump"],text=True).splitlines()
        assert [int(s[5:]) for s in out if s.startswith("rank ")]==direct(n)
        print(out[-1],flush=True)
    for n,m in [(38,18),(40,19),(41,20)]:
        start=time.monotonic()
        try:
            out=subprocess.check_output([exe,str(n),str(m)],text=True,timeout=86)
            print(out,end="",flush=True)
            total=sum(1<<math.gcd(n,j) for j in range(n))//n-2
            assert f" D={total} " in out
        except subprocess.TimeoutExpired as e:
            print("exhaustive search timed out",n,"seconds",round(time.monotonic()-start,1),e.stdout,flush=True)
```
