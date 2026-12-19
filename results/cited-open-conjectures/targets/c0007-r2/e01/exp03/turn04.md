```python
from itertools import combinations
from multiprocessing import get_context
from pathlib import Path
from time import monotonic, sleep
import shutil
import subprocess
import tempfile
from pysat.solvers import Glucose4

out = Path(tempfile.mkdtemp(prefix="ap422d-", dir=".")).resolve()
V = range(25)
edges = list(combinations(V, 2))
idx = {e:i for i,e in enumerate(edges,1)}
bestfile = out / "phases"
print("Artifacts:", out, flush=True)

# Search for useful polarities, not for an upper bound. An edge flip's
# exact AP6 cost is the sum over its five possible positions of
# (# outer prefixes) * (# inner suffixes). A K5 costs one red triangle
# in the common red neighbourhood of the edge.
src = r'''
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <random>
#include <string>
using namespace std;
constexpr int N=25;
using M=array<array<int,N>,N>;
using G=array<unsigned,N>;
G red, champ;
M pre[5], suf[5], tabu;
mt19937 gen(422025);
unsigned lo(int x){return (1u<<x)-1;}
int pick(int n){return gen()%n;}
int tri(unsigned s){
    int ans=0;
    while(s){
        int i=countr_zero(s); s &= s-1;
        unsigned q=s & red[i];
        while(q){int j=countr_zero(q); q &= q-1; ans+=popcount(q&red[j]);}
    }
    return ans;
}
void flip(int i,int j){red[i]^=1u<<j; red[j]^=1u<<i;}
void swapv(int a,int b){
    if(a==b)return;
    for(int i=0;i<N;i++) if(i!=a && i!=b && ((red[i]>>a ^ red[i]>>b)&1)){
        flip(i,a);flip(i,b);
    }
}
void ap(){
    for(int p=1;p<5;p++){
        if(p%2){
            for(int j=1;j<N;j++){
                int sum=0;
                for(int i=0;i<j;i++){
                    pre[p][i][j]=sum;
                    if(!(red[j]>>i&1))sum+=pre[p-1][i][j];
                }
            }
        }else{
            for(int i=0;i<N;i++){
                int sum=0;
                for(int j=N-1;j>i;j--){
                    pre[p][i][j]=sum;
                    if(!(red[i]>>j&1))sum+=pre[p-1][i][j];
                }
            }
        }
    }
    for(int p=3;p>=0;p--){
        if(p%2==0){
            for(int j=1;j<N;j++){
                int sum=0;
                for(int i=j-1;i>=0;i--){
                    suf[p][i][j]=sum;
                    if(!(red[j]>>i&1))sum+=suf[p+1][i][j];
                }
            }
        }else{
            for(int i=0;i<N;i++){
                int sum=0;
                for(int j=i+1;j<N;j++){
                    suf[p][i][j]=sum;
                    if(!(red[i]>>j&1))sum+=suf[p+1][i][j];
                }
            }
        }
    }
}
int main(int argc,char**argv){
    string dest=argv[1], tmp=dest+".tmp";
    for(auto &r:pre[0])r.fill(1);
    for(auto &r:suf[4])r.fill(1);
    int best=100000000, lastbest=-1, tenure=9;
    double wp=1.0;
    for(int step=0;;step++){
        if(step==0 || step-lastbest>1600){
            bool fresh=(step==0 || pick(6)==0);
            if(fresh){
                red={};
                int mode=pick(3);
                for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)
                    if(mode==0 ? j-i>=5 : mode==1 ? (i/5!=j/5) :
                       (j-i>4 ? pick(100)<90 : pick(100)<12))flip(i,j);
            }else{
                red=champ;
                int perturb=2+pick(14);
                for(int z=0;z<perturb;z++){
                    int i=pick(N),j=pick(N);
                    if(pick(6)==0)swapv(i,j);
                    else if(i!=j)flip(i,j);
                }
            }
            tabu={}; lastbest=step;
        }
        if(step%43==0){
            wp=exp((int(pick(241))-120)/80.);
            tenure=3+pick(16);
        }
        ap();
        M dt{}, dp{};
        int nk=0,np=0;
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
            int c=tri(red[i]&red[j]), h=0;
            for(int p=0;p<5;p++)h+=pre[p][i][j]*suf[p][i][j];
            if(red[i]>>j&1){dt[i][j]=-c;dp[i][j]=h;nk+=c;}
            else{dt[i][j]=c;dp[i][j]=-h;np+=pre[4][i][j];}
        }
        nk/=10;
        if(nk+np<best){
            best=nk+np;champ=red;lastbest=step;
            FILE *f=fopen(tmp.c_str(),"w");
            if(!f)return 2;
            fprintf(f,"%d %d %d\n",step,nk,np);
            for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)fputc('0'+((red[i]>>j)&1),f);
            fputc('\n',f);fclose(f);
            if(rename(tmp.c_str(),dest.c_str()))return 3;
            if(best<=12 || step==0)
                cout<<"polarity search "<<step<<" red K5 "<<nk<<" blue AP6 "<<np<<endl;
            if(!best)return 0;
        }
        double val=1e100;
        int x=-1,y=-1;
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
            int dk=dt[i][j], dh=dp[i][j];
            if(tabu[i][j]>step && nk+np+dk+dh>=best)continue;
            double v=dk+wp*dh+(gen()/4294967296.0)*0.75;
            if(v<val){val=v;x=i;y=j;}
        }
        if(x<0)return 4;
        flip(x,y);tabu[x][y]=step+tenure+pick(5);
    }
}
'''

def readhint():
    if bestfile.exists():
        a,b = bestfile.read_text().splitlines()
        assert len(b)==300
        return tuple(map(int,a.split())), [i if c=="1" else -i for i,c in enumerate(b,1)]
    return None, [i if b-a>4 else -i for (a,b),i in idx.items()]

def verify(m, label):
    red = {e for e,i in idx.items() if i in m}
    k = sum(all(e in red for e in combinations(s,2)) for s in combinations(V,5))
    p = sum(all(e not in red for e in ((a,f),(b,f),(b,e),(c,e),(c,d)))
            for a,b,c,d,e,f in combinations(V,6))
    print(label,"direct enumeration: red K5",k,"blue AP6",p,"red edges",len(red),
          "lex red mask",hex(sum(1<<(idx[e]-1) for e in red)),flush=True)
    return k,p

def solve():
    with Glucose4(with_proof=True) as s:
        for vs in combinations(V,5):
            s.add_clause([-idx[e] for e in combinations(vs,2)])
        for a,b,c,d,e,f in combinations(V,6):
            s.add_clause([idx[a,f],idx[b,f],idx[b,e],idx[c,e],idx[c,d]])
        last = None
        while True:
            info,phase = readhint()
            if info!=last:
                s.set_phases(phase)
                last=info
            s.conf_budget(3000)
            ans=s.solve_limited()
            if ans is True:
                assert verify(set(s.get_model()),"SAT on direct CNF")==(0,0)
                return
            if ans is False:
                proof=s.get_proof()
                assert proof
                path=out/"direct.drat"
                with path.open("w") as f:
                    for line in proof: print(line,file=f)
                print("UNCHECKED proof",path,path.stat().st_size,flush=True)
                return

if __name__=="__main__":
    deadline=monotonic()+278
    cc=shutil.which("g++") or shutil.which("clang++")
    h=None
    if cc:
        cpp=out/"hint.cpp"
        cpp.write_text(src)
        exe=out/"hint"
        build=subprocess.run([cc,"-std=c++20","-O3","-march=native",str(cpp),"-o",str(exe)],
                             capture_output=True,text=True)
        if build.returncode==0:
            h=subprocess.Popen([str(exe),str(bestfile)])
        else:
            print("Hint compiler:",build.stderr[:900],flush=True)
    p=get_context("fork").Process(target=solve)
    p.start()
    try:
        while p.is_alive() and monotonic()<deadline:
            if h is not None and h.poll() is not None:
                info,phase=readhint()
                if info and info[1:]==(0,0):
                    assert verify(set(phase),"polarity witness")==(0,0)
                    p.join(5)
                    break
                print("polarity worker exit",h.returncode,flush=True)
                h=None
            sleep(.5)
    finally:
        if h is not None and h.poll() is None:
            h.terminate();h.wait()
        if p.is_alive():
            p.terminate();p.join()
            print("Direct solver stopped without decision",flush=True)
        else:
            p.join()
            print("Direct worker exit",p.exitcode,flush=True)
    info,phase=readhint()
    if info is not None:
        print("Best polarity search step/counts",info,flush=True)
        assert verify(set(phase),"best hint")==info[1:]
```
