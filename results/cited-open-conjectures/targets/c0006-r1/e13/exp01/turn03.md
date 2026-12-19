```python
import os
import shutil
import subprocess
import tempfile
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from math import comb

hosts = [
    ((1,2,3,4,5,6,6,6),(38,73,145,146,76,193,50,44)),
    ((1,2,2,5,5,6,6,6),(38,73,145,146,76,193,50,44)),
    ((1,1,1,6,6,6,6,6),(14,81,161,49,138,76,162,84)),
    ((1,1,2,5,6,6,6,6),(22,41,193,194,97,146,28,44)),
    ((1,1,3,4,6,6,6,6),(22,41,193,194,97,146,28,44)),
]

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
using U = unsigned char;
using Clock = chrono::steady_clock;
const int n=33, P=13;
struct Info { U many[8]{}, blue[8]{}, size=0; };
vector<Info> info;
vector<U> pmincost;
int w[8],A[8],st[8],full,slack,word[33],totalblue[8],seconds;
U counter[34][33]{},ban[33][7]{};
long long nodesP=0,nodesR=0,trials=0,byfirst[8]{};
Clock::time_point deadline;
bool blue(int x,int y) { return !(A[x] & (1<<y)); }
int capC(int j) { return min(6,j/2); }
int capR(int i) { return min(6,(n-i)/2); }

void init() {
    int S=1;
    for(int x=0;x<8;x++) { st[x]=S; S*=w[x]+1; }
    full=S-1;
    info.resize(S);
    pmincost.assign(S,100);
    for(int id=1;id<S;id++) {
        int x=0,h;
        while(!(h=id/st[x]%(w[x]+1))) ++x;
        info[id]=info[id-st[x]];
        info[id].size++;
        info[id].many[h]|=1<<x;
        for(int y=0;y<8;y++) info[id].blue[y]+=blue(x,y);
    }
    int twice=0;
    for(int x=0;x<8;x++) {
        totalblue[x]=info[full].blue[x];
        twice+=w[x]*(33-totalblue[x]);
    }
    slack=twice/2-210;
}
void setban(int pos,int x,int previous,bool backwards) {
    for(int k=0;k<=6;k++) {
        int mask=0;
        for(int y=0;y<8;y++)
            if(blue(x,y) && info[previous].blue[y]+int(backwards)>=7-k)
                mask|=1<<y;
        ban[pos][k]=mask;
    }
}
// In a forward prefix, o_i=k and a future type x repeated h times
// force an AP14 if h>=7-k and there are >=7-k earlier blue-to-x
// rows before i, also blue(i,x). Use the transposed staircase for a
// backward suffix: count columns from j inclusive instead of exclusive.
void prefix(int j,int id,int cost) {
    ++nodesP;
    pmincost[id]=min<U>(pmincost[id],cost);
    if(j==P) return;
    int types=info[full-id].many[1];
    while(types) {
        int x=__builtin_ctz(types); types&=types-1;
        int next=id+st[x], rem=full-next, c=cost,e=0;
        U* dst=counter[j+1];
        memcpy(dst,counter[j],j);
        bool ok=true;
        for(int i=j-1;i>=0;i--) if(blue(x,word[i])) {
            if(e>=6) {ok=false;break;}
            int o=dst[i];
            if(o>e) { c+=o-e-1;e=o; }
            else {
                c+=e-o;dst[i]=e+1;
                if(ban[i][e+1]&info[rem].many[6-e]) {ok=false;break;}
            }
            if(c>slack) {ok=false;break;}
        }
        if(!ok || (c+=capC(j)-e)>slack) continue;
        word[j]=x;dst[j]=0;setban(j,x,id,false);
        prefix(j+1,next,c);
    }
}
enum {MISS,HIT,TIMEOUT};
int suffix(int d,int rem,int b) {
    ++nodesR;
    if((nodesR&65535)==0 && Clock::now()>deadline) return TIMEOUT;
    if(!rem) return HIT;
    int i=n-1-d, types=info[rem].many[1];
    while(types) {
        int x=__builtin_ctz(types);types&=types-1;
        ++trials;
        int r=rem-st[x], budget=b, o=0, floor=pmincost[r];
        if(floor>budget) continue;
        U* dst=counter[d+1];
        memcpy(dst+i+1,counter[d]+i+1,d);
        bool ok=true;
        for(int j=i+1;j<n;j++) if(blue(x,word[j])) {
            int e=dst[j];
            if(e>=6) {ok=false;break;}
            if(o>e) {
                budget-=o-e-1;dst[j]=o;
                if(ban[j][o]&info[r].many[7-o]) {ok=false;break;}
            } else { budget-=e-o;o=e+1; }
            if(budget<floor) {ok=false;break;}
        }
        if(!ok || (budget-=capR(i)-o)<floor) continue;
        dst[i]=0;word[i]=x;
        if(d>=14) {
            // Column deficits below concern columns in the suffix, while
            // floor charges only completed columns and cells in the prefix.
            int need=0;
            for(int j=i;j<n;j++) {
                need+=max(0,capC(j)-dst[j]-info[r].blue[word[j]]);
                if(need+floor>budget) {ok=false;break;}
            }
            if(!ok) continue;
        }
        setban(i,x,full-rem,true);
        long long start=trials;
        int out=suffix(d+1,r,budget);
        if(d==0) byfirst[x]=trials-start;
        if(out!=MISS) return out;
    }
    return MISS;
}
int main(int argc,char**argv) {
    for(int j=0;j<8;j++) w[j]=atoi(argv[j+1]);
    for(int j=0;j<8;j++) A[j]=atoi(argv[j+9]);
    seconds=atoi(argv[17]);init();
    prefix(0,0,0);
    int exact=0;
    for(int id=0;id<=full;id++) {
        if(info[id].size==P && pmincost[id]<=slack) exact++;
        if(info[id].size<=P) continue;
        int types=info[id].many[1];
        while(types) {
            int x=__builtin_ctz(types);types&=types-1;
            pmincost[id]=min(pmincost[id],pmincost[id-st[x]]);
        }
    }
    deadline=Clock::now()+chrono::seconds(seconds);
    int res=suffix(0,full,slack);
    printf("%s slack=%d prefix_nodes=%lld viable_size13_multisets=%d suffix_nodes=%lld trials=%lld branches=",
           res==HIT?"HIT":(res==MISS?"EXHAUSTED":"INCOMPLETE"),slack,nodesP,exact,nodesR,trials);
    for(auto x:byfirst) printf(" %lld",x);
    puts("");
    if(res==HIT) {
        printf("WORD ");for(int x:word) printf("%d",x);puts("");
    }
}
'''

def verify(word, A, w):
    assert tuple(word.count(x) for x in range(8)) == w
    def red(i,j):
        return A[word[i]] >> word[j] & 1
    tri = sum(red(i,j)*red(i,k)*red(j,k) for i,j,k in combinations(range(33),3))
    @lru_cache(None)
    def ext(i,j,at_high,k):
        if not k:
            return 1
        if j-i-1 < k:
            return 0
        if at_high:
            return sum(ext(s,j,False,k-1) for s in range(i+1,j) if not red(s,j))
        return sum(ext(i,s,True,k-1) for s in range(i+1,j) if not red(i,s))
    ap = sum(ext(i,j,True,12) for i,j in combinations(range(33),2) if not red(i,j))
    print("BITS","".join(str(red(i,j)) for i,j in combinations(range(33),2)))
    print("red MC3:",tri,"/",comb(33,3),"blue AP14:",ap,"/",comb(33,14),flush=True)
    assert tri == ap == 0

compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if compiler is None:
    print("No native C++ compiler; order search not run.")
else:
    with tempfile.TemporaryDirectory() as td:
        s,exe = Path(td)/"search.cpp", Path(td)/"search"
        s.write_text(src)
        subprocess.run([compiler,"-std=c++17","-O3","-DNDEBUG",str(s),"-o",str(exe)],check=True)
        for idx,(w,A) in enumerate(hosts):
            out = subprocess.check_output([os.fspath(exe),*map(str,(*w,*A,47))],text=True)
            print("HOST",idx,out.strip(),flush=True)
            if out.startswith("HIT"):
                verify(tuple(map(int,out.split("WORD ")[1].strip())),A,w)
                break
```
