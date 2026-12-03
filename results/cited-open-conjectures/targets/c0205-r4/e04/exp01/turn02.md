```python
from pathlib import Path
import ctypes, json, statistics, subprocess, time

W = Path("/home/runner/work/_temp/w/heavy311-5xhltfz1")
cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
using namespace std;
using U = uint64_t;
struct Cut {
    int x,y;
    U heav;
    array<unsigned char,11> hc{},ht{};
};
static vector<Cut> cuts;
static int r,p,q,l,h,C,T,P,Q,sc,st;
static int pc(int m){return __builtin_popcount((unsigned)m);}
extern "C" int init(int R,int A,int B,int L,int H){
    r=R;p=A;q=B;l=L;h=H;
    P=(1<<p)-1; Q=((1<<q)-1)<<p;
    C=P|(r<<10); T=Q|(r<<10);
    sc=h-l-p-4*r; st=h-l-q-4*r;
    cuts.clear();
    const int lightcap=l-(3-r)+1;
    for(int s=0;s<2048;s++) if(pc(s)==2){
        int rest=2047^s;
        for(int x=(rest-1)&rest;x;x=(x-1)&rest){
            int y=rest^x;
            if(pc(x)<2 || pc(y)<2) continue;
            Cut c{}; c.x=x;c.y=y;
            int upPC=0,upTQ=0,minLout=0,minLin=0;
            bool ok=true;
            for(int i=0;i<11;i++){
                int bit=1<<i;
                int out=2047^bit, in=out;
                if(x&bit) out&=~y;
                if(y&bit) in&=~x;
                if(P&bit){
                    int a=pc(out&C), b=min(lightcap,pc(out&Q));
                    if(a+b<3) ok=false;
                    upPC+=min(a,3); minLout+=max(0,3-a);
                }
                if(Q&bit){
                    int a=pc(in&T), b=min(lightcap,pc(in&P));
                    if(a+b<3) ok=false;
                    upTQ+=min(a,3); minLin+=max(0,3-a);
                }
                c.hc[i]=pc(in&P); c.ht[i]=pc(out&Q);
            }
            if(!ok || upPC<3*p-l || upTQ<3*q-l || minLout>l || minLin>l) continue;
            for(int i=p;i<11;i++) if(x&(1<<i))
                for(int j=0;j<p+r;j++){
                    int v=(j==p?10:j);
                    if(y&(1<<v)) c.heav|=U(1)<<((i-p)*(p+r)+j);
                }
            if(c.heav) cuts.push_back(c);
        }
    }
    return cuts.size();
}
extern "C" int scan(const int* E,int* output,int* counts){
    int dc[11]{},dt[11]{},edge[36]{};
    U H=0;
    for(int k=0;k<h;k++){
        int i=E[k]/11,j=E[k]%11;
        int b=(i-p)*(p+r)+(j==10&&r?p:j);
        edge[b]=k; H|=U(1)<<b; dc[j]++;dt[i]++;
        counts[k]=0;
    }
    for(int i=0;i<11;i++)
        if(dc[i]>4+sc || dt[i]>4+st) return 0;
    int pos=0;
    for(const Cut& c:cuts){
        U z=c.heav&H;
        if(!z || (z&(z-1))) continue;
        bool ok=true;
        int ac=0,at=0;
        for(int i=0;i<11;i++){
            int b=1<<i;
            if(C&b){
                if(c.hc[i]+dc[i]<4){ok=false;break;}
                ac+=min((int)c.hc[i],4+sc-dc[i]);
            }
            if(T&b){
                if(c.ht[i]+dt[i]<4){ok=false;break;}
                at+=min((int)c.ht[i],4+st-dt[i]);
            }
        }
        if(!ok || ac<3*p-l || at<3*q-l) continue;
        int k=edge[__builtin_ctzll(z)];
        counts[k]++;
        if(output) output[pos]=(k<<22)|(c.x<<11)|c.y;
        pos++;
    }
    return pos;
}
'''
(W/"cut.cpp").write_text(cpp)
subprocess.run(["g++","-O3","-std=c++17","-shared","-fPIC",str(W/"cut.cpp"),"-o",str(W/"cut.so")], check=True)
mod = r'''
from pathlib import Path
import ctypes, json
from forests import profiles
W=Path(__file__).resolve().parent
lib=ctypes.CDLL(str(W/"cut.so"))
I=ctypes.c_int
ip=ctypes.POINTER(I)
lib.scan.argtypes=[ip,ip,ip]
out=(I*28050)()
def start(idx):
    return lib.init(*profiles[idx])
def scan(E,full=False):
    a=(I*len(E))(*(11*u+v for u,v in E))
    counts=(I*len(E))()
    n=lib.scan(a,out if full else None,counts)
    if full:
        opts=[[] for _ in E]
        for t in out[:n]:
            opts[t>>22].append(((t>>11)&2047,t&2047))
        return opts
    return list(counts)
def rows(idx):
    return json.loads((W/f"forests{idx}.json").read_text())
'''
(W/"cut.py").write_text(mod)
import sys
sys.path.insert(0,str(W))
from cut import start,scan,rows,profiles
for idx,prof in enumerate(profiles):
    t=time.monotonic()
    pre=start(idx)
    mins=[]; sums=[]; zero=0; zweight=0
    for E,m in rows(idx):
        counts=scan(E)
        mins.append(min(counts)); sums.append(sum(counts))
        if not min(counts):
            zero+=1; zweight+=m
    print(idx,"base cuts",pre,"classes with impossible heavy arc",zero,
          "labeled",zweight,"min-options (min,median,max)",(min(mins),statistics.median(mins),max(mins)),
          "total-options median/max",(statistics.median(sums),max(sums)),
          "seconds",round(time.monotonic()-t,2),flush=True)
```
