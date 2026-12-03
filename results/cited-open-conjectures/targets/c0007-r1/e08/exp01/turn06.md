```python
from itertools import combinations
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# The failed assertion in turn 5 tested a converse that need not hold:
# exhausting four outward peels does not certify AP6 avoidance. Check
# the exception locations only AFTER the direct ordered-path test.
def peel(n, B, inward):
    rem = set(B)
    ranks = {}
    for r in range(4):
        row = (r % 2 == 0) == inward
        first = {}
        for i,j in rem:
            key = i if row else j
            v = (j if inward else -j) if row else (-i if inward else i)
            if key not in first or v < first[key][0]:
                first[key] = v,(i,j)
        take = {p for _,p in first.values()}
        ranks.update(dict.fromkeys(take,r))
        rem -= take
    return ranks, rem

for n in (6,7,8):
    E = set(combinations(range(1,n+1),2))
    paths = [{(a,f),(b,f),(b,e),(c,e),(c,d)}
             for a,b,c,d,e,f in combinations(range(1,n+1),6)]
    exc = {(1,2):(0,0),(1,3):(0,1),(2,3):(2,0),(1,4):(0,2),
           (n-1,n):(1,0),(n-2,n):(1,1)}
    counts = Counter()
    for missing in combinations(sorted(E),len(E)-(4*n-10)):
        D = set(missing)
        if any(D.isdisjoint(P) for P in paths):
            counts["directly rejected"] += 1
            continue
        B = E-D
        H,r = peel(n,B,False)
        T,s = peel(n,B,True)
        assert not r and not s
        assert {p:(H[p],T[p]) for p in B if H[p]+T[p]!=3} == exc
        counts["directly accepted"] += 1
    print("extremal-size subsets",n,dict(counts),flush=True)

# Search the zero-miss language in the opposite direction, with no
# reliance on the exception locations. Outgoing row words are D C* M A*
# from left to right (boundary slots omitted). Column words are A M* C D*
# from top to bottom. A row is unborn, active, or retired according as
# it still needs D, still needs M, or can receive only column minima.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=uint32_t;
using Clock=chrono::steady_clock;
int n,delta,target,cap,firstred;
U nbr[26];
unsigned long long nodes[26],passes[26],leaves,checks;
Clock::time_point deadline;
bool stopped;
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
U bit(int i){return U(1)<<i;}
U low(int k){return bit(k)-1;}
int lim[]={25,18,12,5,0};
struct QC {
    int t,m,exfree,retneed,need[26];
    U all,ret;
    bool test(U q,U next,U common,int size,int sum,int other){
        while(next){
            U b=next&-next;next-=b;
            int v=lo(b),k=size+1;
            U Q=q|b,red=all&~(nbr[v]|b),R=common&red;
            int demand=max(0,m+pc(R)-lim[k]);
            int a=sum+need[v],z=other-((ret&b)?need[v]:0);
            if(demand>m)return false;
            if(delta==7 && demand>a+exfree)return false;
            // Each future column has just one A for all retired rows.
            if(!(Q&~ret) && demand+z>m)return false;
            if(k==4){if(R)return false;}
            else if(!test(Q,next&red,R,k,a,z))return false;
        }
        return true;
    }
};
bool viable(int t,U unborn,U active,U retired){
    if(!delta)return true;
    int m=n-t;
    // At cut before column t (1-based), older rows still waiting for D
    // are blocked. The newly introduced vertex t is not a blocked row.
    U blocked=unborn & low(t-1);
    if(pc(blocked)>3)return false;
    int k=0;
    for(U z=blocked;z;z&=z-1){
        int i=lo(z);
        if(t-1-i>lim[++k])return false;
    }
    QC c{}; c.t=t;c.m=m;c.all=low(t);c.ret=retired;
    c.exfree=2*(4*n-10)-delta*n;
    int req=0,oldslots=0,retneed=0;
    for(int i=0;i<t;i++){
        int d=pc(nbr[i]);
        if(d+m<delta)return false;
        int a=c.need[i]=max(0,delta-d);
        c.exfree-=max(0,d-delta);
        req+=a;
        if(retired&bit(i))retneed+=a;
        if(active&bit(i))oldslots++;
        if(unborn&bit(i))oldslots+=2;
    }
    // A, C from the unprocessed columns; M, D from old rows.
    if(c.exfree<0||retneed>m||req>m+max(0,m-1)+oldslots)return false;
    return c.test(0,c.all,c.all,0,0,retneed);
}
void dfs(int t,U unborn,U active,U retired){
    if(stopped)return;
    nodes[t]++;
    if((++checks&4095)==0 && Clock::now()>=deadline){stopped=true;return;}
    if(!viable(t,unborn,active,retired))return;
    passes[t]++;
    if(t==target){
        leaves++;
        if(t==n && delta){
            printf("CANDIDATE blue column masks (bit zero = vertex 1):");
            for(int j=0;j<n;j++)printf(" %x",nbr[j]&low(j));
            puts("");fflush(stdout);stopped=true;
        }
        return;
    }
    int j=t; // zero-based new column
    auto extend=[&](U S,U ds,U ms){
        if(firstred>=0 && j<6){
            int off=j*(j-1)/2;
            for(int i=0;i<j && off+i<=firstred;i++)
                if(bool(S&bit(i))!=(off+i<firstred))return;
        }
        nbr[j]=S;
        for(U z=S;z;z&=z-1)nbr[lo(z)]|=bit(j);
        U B=unborn&~ds,A=(active&~ms)|ds,R=retired|ms;
        if(j>=2 && j<=n-3)B|=bit(j);
        if(j==1 || j==n-2)A|=bit(j);
        dfs(j+1,B,A,R);
        for(U z=S;z;z&=z-1)nbr[lo(z)]^=bit(j);
        nbr[j]=0;
    };
    if(j==1){extend(1,0,0);return;}
    if(j==n-1){
        if(unborn)return;
        for(U u=retired;u&&!stopped;u&=u-1){
            U a=u&-u;
            if(!(active&(a-1)))extend(a|active,0,active);
        }
        return;
    }
    for(U us=retired;us&&!stopped;us&=us-1){
        U a=us&-us;
        for(U vs=active&~(a|(a-1));vs&&!stopped;vs&=vs-1){
            U c=vs&-vs, mset=active&(c-1)&~(a|(a-1)), dset=unborn&~(c|(c-1));
            for(U ds=dset;;ds=(ds-1)&dset){
                for(U ms=mset;;ms=(ms-1)&mset){
                    extend(a|c|ms|ds,ds,ms);
                    if(!ms||stopped)break;
                }
                if(!ds||stopped)break;
            }
        }
    }
}
int main(int argc,char**argv){
    n=atoi(argv[1]);delta=atoi(argv[2]);target=atoi(argv[3]);
    firstred=atoi(argv[4]);int seconds=atoi(argv[5]);
    deadline=Clock::now()+chrono::seconds(seconds);
    dfs(1,0,0,1);
    printf("n=%d delta>=%d depth=%d firstred=%d %s leaves=%llu\n",
           n,delta,target,firstred,stopped?"STOPPED":"COMPLETE",leaves);
    printf("passing prefixes by depth:");
    for(int i=1;i<=target;i++)printf(" %llu",passes[i]);
    puts("");
}
'''
with TemporaryDirectory() as d:
    p=Path(d)/"credit.cpp"
    exe=Path(d)/"credit"
    p.write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p),"-o",str(exe)],check=True)
    def run(n,delta,depth,first,seconds):
        out=subprocess.check_output([str(exe),*map(str,(n,delta,depth,first,seconds))],text=True)
        print(out,end="",flush=True)
        if "CANDIDATE" in out:
            cols=[int(x,16) for x in out.splitlines()[0].split(":")[1].split()]
            E=list(combinations(range(n),2))
            B={(i,j) for i,j in E if cols[j]>>i&1}
            r=sum(all(p not in B for p in combinations(q,2)) for q in combinations(range(n),5))
            a=sum(all(p in B for p in ((i,f),(b,f),(b,e),(c,e),(c,j)))
                  for i,b,c,j,e,f in combinations(range(n),6))
            assert (len(B),r,a)==(90,0,0)
            print("verified red mask",hex(sum(1<<k for k,p in enumerate(E) if p not in B)),
                  "hits among 53130 five-sets and 177100 six-sets",r,a,flush=True)
            raise SystemExit
        return out
    for n,expected in [(6,5),(7,65),(8,counts["directly accepted"])]:
        assert f"COMPLETE leaves={expected}\n" in run(n,0,n,-1,5)
    run(25,7,10,-1,16)
    # Column-major first-red partition, the six live branches from turn 4.
    for i,j in [(3,4),(2,5),(3,5),(4,5),(1,6),(2,6)]:
        rank=(j-1)*(j-2)//2+i-1
        run(25,7,25,rank,34)
```
