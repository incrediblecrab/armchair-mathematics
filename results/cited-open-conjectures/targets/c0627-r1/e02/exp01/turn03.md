```python
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;

using V=array<int,25>;
using B=array<int,32>;
using Clock=chrono::steady_clock;
struct Cut {unsigned m; int h;};
using Clause=vector<Cut>;
int pc(unsigned m){return __builtin_popcount(m);}
int bit(unsigned m){return __builtin_ctz(m);}
int q,s,L,D,U;
unsigned E,rect[32][32];
int highcap[32][32],lowcap[32][32];
vector<B> margins,rr,cc;
vector<Clause> clauses;
long long models,blocked,universal,nodes;
Clock::time_point deadline;

void build_margins(){
    margins.clear();
    for(int t=0;t<q;t++){
        int v[5]={(q-t)%q,t,t,t,(2*q-2*t)%q};
        int n=(L-accumulate(v,v+5,0))/q;
        for(int a=0;a<=n;a++)for(int b=0;b<=n-a;b++)
        for(int c=0;c<=n-a-b;c++)for(int d=0;d<=n-a-b-c;d++){
            int z[5]={a,b,c,d,n-a-b-c-d};
            B p{};
            for(int i=1;i<32;i++)
                p[i]=p[i&(i-1)]+v[bit(i)]+q*z[bit(i)];
            margins.push_back(p);
        }
    }
}

vector<B> order_margins(bool columns){
    int w[5];
    for(int i=0;i<5;i++)
        w[i]=pc(columns?rect[31][1<<i]:rect[1<<i][31]);
    vector<pair<int,int>> rank;
    for(int j=0;j<(int)margins.size();j++){
        int dist=0;bool ok=true;
        for(int i=0;i<5;i++){
            int a=margins[j][1<<i];
            if(a>w[i]*(q-1)){ok=false;break;}
            dist+=abs(s*a-L*w[i]);
        }
        if(ok)rank.emplace_back(dist,j);
    }
    sort(rank.begin(),rank.end());
    vector<B> result;
    for(auto p:rank)result.push_back(margins[p.second]);
    return result;
}

void setup(unsigned mask){
    E=mask; clauses.clear();
    for(int i=0;i<32;i++)for(int j=0;j<32;j++){
        unsigned m=0;
        for(unsigned a=i;a;a&=a-1)m|=(unsigned)j<<(5*bit(a));
        m&=E;rect[i][j]=m;
        int n=pc(m);
        highcap[i][j]=(q-1)*n;
        lowcap[i][j]=max(n,highcap[i][j]-D);
    }
    rr=order_margins(false);cc=order_margins(true);
}

// At h=0 this examines the actual caps. At larger h it can certify
// a pair simultaneously for many matrices. A visit limit is only used
// in the heuristic passes; failure there never eliminates a candidate.
bool find_pair(const int actual[32][32],int h,int limit,B& r,B& c){
    int bound[32][32];
    for(int i=0;i<32;i++)for(int j=0;j<32;j++)
        bound[i][j]=max(lowcap[i][j],actual[i][j]-h);
    vector<const B*> rows;
    for(auto &a:rr){
        bool ok=true;
        for(int i=1;i<32;i++)if(a[i]>bound[i][31]){ok=false;break;}
        if(ok){rows.push_back(&a);if((int)rows.size()==limit)break;}
    }
    if(rows.empty())return false;
    int visited=0;
    for(auto &b:cc){
        bool ok=true;
        for(int j=1;j<32;j++)if(b[j]>bound[31][j]){ok=false;break;}
        if(!ok)continue;
        if(++visited>limit)break;
        int ub[32];
        for(int i=1;i<31;i++){
            int v=bound[i][31];
            for(int j=1;j<31;j++)v=min(v,bound[i][j]+L-b[j]);
            ub[i]=v;
        }
        for(const B* a:rows){
            bool good=true;
            for(int i=1;i<31;i++)if((*a)[i]>ub[i]){good=false;break;}
            if(good){r=*a;c=b;return true;}
        }
    }
    return false;
}

Clause blockers(const B& r,const B& c){
    Clause v,ans;
    for(int i=1;i<32;i++)for(int j=1;j<32;j++){
        int need=r[i]+c[j]-L;
        if(need>lowcap[i][j])
            v.push_back({rect[i][j],highcap[i][j]-need+1});
    }
    sort(v.begin(),v.end(),[](Cut a,Cut b){
        if(a.h!=b.h)return a.h<b.h;
        if(pc(a.m)!=pc(b.m))return pc(a.m)>pc(b.m);
        return a.m<b.m;
    });
    for(Cut x:v){
        bool redundant=false;
        for(Cut y:ans)if(!(x.m&~y.m)){redundant=true;break;}
        if(!redundant)ans.push_back(x);
    }
    return ans;
}
int sum_on(const V& d,unsigned m){
    int x=0;while(m){x+=d[bit(m)];m&=m-1;}return x;
}

// Integer solver for a conjunction of lower bounds on rectangular
// deficit sums. Choose a still-needed deficit unit in a violated cut.
// Two cells with identical active cut incidence are interchangeable.
bool meet(const Clause& forced,V& d,int left){
    if((++nodes&65535)==0 && Clock::now()>deadline)throw 1;
    int best=-1,slack=100000;
    vector<int> active;
    for(int i=0;i<(int)forced.size();i++){
        auto [m,h]=forced[i];
        int used=sum_on(d,m),need=h-used;
        if(need<=0)continue;
        int room=min(left,pc(m)*U-used);
        if(need>room)return false;
        if(room-need<slack){best=i;slack=room-need;}
        active.push_back(i);
    }
    if(best<0){
        // Balanced fill is a heuristic only, not a restriction.
        for(int k=1;left && k<=U;k++)
            for(unsigned a=E;a&&left;a&=a-1){
                int i=bit(a);if(d[i]<k){++d[i];--left;}
            }
        if(left)abort();
        return true;
    }
    unsigned m=forced[best].m;
    vector<pair<int,int>> moves;
    for(unsigned a=m;a;a&=a-1){
        int i=bit(a);if(d[i]==U)continue;
        int score=0;for(int u:active)score+=(forced[u].m>>i)&1;
        moves.emplace_back(-score,i);
    }
    sort(moves.begin(),moves.end());
    unsigned tried=0;
    for(auto p:moves){
        int i=p.second;
        bool dominated=false;
        for(unsigned b=tried;b;b&=b-1){
            int j=bit(b);bool sup=true;
            for(int u:active)
                if(((forced[u].m>>i)&1) && !((forced[u].m>>j)&1)){sup=false;break;}
            if(sup){dominated=true;break;}
        }
        if(dominated)continue;
        tried|=1u<<i;
        ++d[i];if(meet(forced,d,left-1))return true;--d[i];
    }
    return false;
}

bool next_model(Clause& forced,V& d){
    d.fill(0);
    if(!meet(forced,d,D))return false;
    const Clause* violated=nullptr;
    for(auto &cl:clauses){
        bool sat=false;
        for(Cut x:cl)if(sum_on(d,x.m)>=x.h){sat=true;break;}
        if(!sat && (!violated || cl.size()<violated->size()))violated=&cl;
    }
    if(!violated)return true;
    for(Cut x:*violated){
        forced.push_back(x);
        if(next_model(forced,d))return true;
        forced.pop_back();
    }
    return false;
}

bool close_support(unsigned mask){
    setup(mask);B r,c;
    if(find_pair(highcap,D,24,r,c)){++universal;return true;}
    while(true){
        if(Clock::now()>deadline)throw 1;
        Clause forced;V d;
        if(!next_model(forced,d))return true;
        int actual[32][32];
        for(int i=0;i<32;i++)for(int j=0;j<32;j++)
            actual[i][j]=highcap[i][j]-sum_on(d,rect[i][j]);
        ++models;
        if(!find_pair(actual,(D+1)/2,16,r,c) &&
           !find_pair(actual,max(1,D/4),24,r,c) &&
           !find_pair(actual,0,1000000,r,c)){
            printf("SURVIVOR q=%d s=%d\n",q,s);
            for(int i=0;i<25;i++)
                printf("%d%c",((E>>i)&1)?q-1-d[i]:0,i%5==4?'\n':' ');
            fflush(stdout);return false;
        }
        Clause cl=blockers(r,c);
        if(cl.empty()){++universal;return true;}
        for(auto x:cl)if(x.h<=0 || sum_on(d,x.m)>=x.h)abort();
        clauses.push_back(move(cl));++blocked;
    }
}

int main(int argc,char** argv){
    deadline=Clock::now()+chrono::seconds(atoi(argv[1]));
    int firstq=atoi(argv[2]),firsts=atoi(argv[3]);
    unsigned firstmask=strtoul(argv[4],nullptr,10);
    vector<array<array<unsigned,32>,5>> transform;
    int a[3]={1,2,3};
    do{
        int b[3]={1,2,3};
        do{
            int ri[5]={0,a[0],a[1],a[2],4},ci[5]={0,b[0],b[1],b[2],4};
            for(int tr=0;tr<2;tr++){
                array<array<unsigned,32>,5> z{};
                for(int i=0;i<5;i++)for(int m=1;m<32;m++){
                    int j=bit(m);
                    z[i][m]=z[i][m&(m-1)]|
                      (1u<<(tr?5*ci[j]+ri[i]:5*ri[i]+ci[j]));
                }
                transform.push_back(z);
            }
        }while(next_permutation(b,b+3));
    }while(next_permutation(a,a+3));
    for(q=firstq;q<=16;q*=2){
        L=6*q;U=q-2;build_margins();
        for(s=q==firstq?firsts:14;s<=25;s++){
            D=(q-1)*s-(12*q-6);models=blocked=universal=nodes=0;
            vector<unsigned char> seen(1u<<25);
            long long orbits=0,labeled=0,skip=0;
            for(unsigned m=(1u<<s)-1;m<(1u<<25);){
                unsigned lo=m&-m,r=m+lo,nxt=r|(((m^r)>>2)/lo);
                if(!seen[m]){
                    int weight=0;
                    for(auto &z:transform){
                        unsigned y=z[0][m&31]|z[1][m>>5&31]|z[2][m>>10&31]|
                                   z[3][m>>15&31]|z[4][m>>20&31];
                        if(!seen[y]){++weight;seen[y]=1;}
                    }
                    if(q==firstq && s==firsts && m<firstmask)skip+=weight;
                    else{
                        try{if(!close_support(m))return 0;}
                        catch(int){
                            printf("PARTIAL q=%d s=%d next_mask=%u orbits=%lld labeled=%lld skipped=%lld models=%lld exclusions=%lld universal=%lld integer_nodes=%lld\n",
                                q,s,m,orbits,labeled,skip,models,blocked,universal,nodes);return 0;
                        }
                        ++orbits;labeled+=weight;
                    }
                }
                m=nxt;
            }
            long long expected=1;for(int i=1;i<=s;i++)expected=expected*(26-i)/i;
            if(skip+labeled!=expected)abort();
            printf("EXHAUSTED q=%d s=%d orbits=%lld labeled=%lld skipped=%lld models=%lld exclusions=%lld universal=%lld integer_nodes=%lld\n",
                q,s,orbits,labeled,skip,models,blocked,universal,nodes);fflush(stdout);
        }
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p / "caps.cc").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    assert cc, "No native compiler available"
    subprocess.run([cc, "-O3", "-std=c++17", str(p / "caps.cc"), "-o", str(p / "caps")],
                   check=True)
    env = dict(os.environ, OMP_NUM_THREADS="1")
    out = subprocess.run([str(p / "caps"), "255", "8", "14", "0"],
                         env=env, text=True, stdout=subprocess.PIPE, check=True).stdout
    print(out, flush=True)
    if "SURVIVOR" in out:
        import base64, itertools, zlib
        import numpy as np
        lines = out.split("SURVIVOR ")[1].splitlines()
        q = int(lines[0].split()[0].split("=")[1])
        M = np.array([list(map(int, row.split())) for row in lines[1:6]])
        assert M.sum() == 12*q-6 and np.max(M) < q
        def margins(bounds):
            for a,b,c,d in itertools.product(*(range(int(h)+1) for h in bounds[:4])):
                e = 6*q-a-b-c-d
                if 0<=e<=bounds[4] and not any(v%q for v in (c+d+e,b+d+e,b+c+e)):
                    yield a,b,c,d,e
        P = (np.arange(32)[:,None]>>np.arange(5))&1
        H = P@M
        R,C = list(margins(M.sum(1))),list(margins(M.sum(0)))
        tab = bytearray()
        for r in R:
            for c in C:
                bad = np.flatnonzero(P@r > np.minimum(H,c).sum(1))
                assert len(bad), ("Failed independent certificate",r,c)
                tab.append(int(bad[0]))
        print("VERIFIED N=0; lexicographic bounded margin counts",len(R),len(C),
              "R-major row-mask table",base64.b85encode(zlib.compress(tab,9)).decode())
```
