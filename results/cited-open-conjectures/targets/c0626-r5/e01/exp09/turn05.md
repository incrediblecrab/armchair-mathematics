```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
using U=uint32_t;
using A=array<int,6>;
constexpr int Q=32,B=2*Q-7;
constexpr U ALL=UINT32_MAX;
struct Node {array<U,2*Q> s{}; int l=-1,r=-1,n=1,a=0,b=0,d=0;};
vector<Node> pool;
int root[B+1][Q+1][2], ts[Q], signs[10];
U hit[Q][2][65536];
A m, W;
using Nodes=array<int,6>;
long long ticks=0, boxes=0, t0boxes=0, halfboxes=0, otherboxes=0, splits=0, exactboxes=0;
int completed=0,nonzero=0;
auto starttime=chrono::steady_clock::now();
void status(const char *msg){
    printf("%s: completed order multisets=%d, current nonzero-delta count=%d, boxes visited=%lld; "
           "closed at t=0:%lld, through q/2:%lld, through other t:%lld, by refinement:%lld; "
           "option-tree splits=%lld\n",msg,completed,nonzero,boxes,t0boxes,halfboxes,otherboxes,exactboxes,splits);
    fflush(stdout);
}
void clockcheck(){
    if((++ticks&4095)==0 && chrono::steady_clock::now()-starttime>chrono::seconds(273)){
        status("Time cutoff; unfinished stratum is not claimed exhaustive"); exit(0);
    }
}
U plusset(U a,U b){
    if(!a||!b) return 0;
    if(a==1||b==ALL) return b;
    if(b==1||a==ALL) return a;
    int x=__builtin_popcount(a), y=__builtin_popcount(b);
    if(x+y>Q) return ALL;
    if(x<y) swap(a,b);
    U out=0;
    while(b){
        int k=__builtin_ctz(b);
        out|=(a<<k)|(a>>((-k)&31));
        if(out==ALL) break;
        b&=b-1;
    }
    return out;
}
int tree(const vector<Node>& leaves,int lo,int hi){
    int i=pool.size();pool.emplace_back();
    if(hi-lo==1){pool[i]=leaves[lo];return i;}
    int mid=(lo+hi)/2,l=tree(leaves,lo,mid),r=tree(leaves,mid,hi);
    auto &v=pool[i];
    v.l=l;v.r=r;v.n=hi-lo;
    for(int x=0;x<2*Q;x++) v.s[x]=pool[l].s[x]&pool[r].s[x];
    return i;
}
int wid(int w,int x){return min({x,max(0,Q-1-w),2*Q-2-w-x});}
bool fills(const A& widths,int t,int omit=-1){
    int H=1,n=1,M=1;
    for(int i=5;i>=0;i--){
        if(i==omit) continue;
        if(widths[i]<0) return false;
        M=m[i]; n=min(M/H,n+widths[i]);
        if(n==M/H){H=M;n=1;}
    }
    return H==M && t%(Q/H)==0;
}
bool widthTest(int t,int pos){
    A lo,hi;
    if(!t){
        for(int i=0;i<6;i++) lo[i]=wid(W[i],Q);
        for(int i=0;i<6;i++) if(fills(lo,0,i)) return true;
        return false;
    }
    for(int i=0;i<6;i++){
        int x=(pos&(1<<i))?t:Q-t;
        lo[i]=wid(W[i],x);hi[i]=wid(W[i],x+Q);
        if(lo[i]<0) return false;
    }
    for(int i=0;i<6;i++) if(hi[i]>=0){
        int a=lo[i];lo[i]=hi[i];
        for(int j=0;j<i;j++) if(hi[j]>=0){
            int b=lo[j];lo[j]=hi[j];
            if(fills(lo,t)) return true;
            lo[j]=b;
        }
        lo[i]=a;
    }
    return false;
}
U profileTest(const Nodes &ids,int t,int pos,U need){
    if(!t){
        U pre[7]={1},s=1;
        for(int i=0;i<6;i++) pre[i+1]=plusset(pre[i],pool[ids[i]].s[Q]);
        for(int i=5;i>=0;i--){
            if(plusset(pre[i],s)&1) return need;
            s=plusset(s,pool[ids[i]].s[Q]);
        }
        return 0;
    }
    U lo[6],hi[6];
    for(int i=0;i<6;i++){
        int x=(pos&(1<<i))?t:Q-t;
        lo[i]=pool[ids[i]].s[x];hi[i]=pool[ids[i]].s[x+Q];
        if(!(lo[i]|hi[i])) return 0;
    }
    U got=0;
    for(int i=0;i<6;i++) if(hi[i])
    for(int j=0;j<i;j++) if(hi[j]){
        U s=plusset(hi[i],hi[j]);
        for(int k=0;k<6 && s;k++) if(k!=i&&k!=j) s=plusset(s,lo[k]);
        got|=hit[t][0][s&65535]|hit[t][1][s>>16];
        if((got&need)==need) return need;
    }
    return got&need;
}
void refine(Nodes &ids,int pos,U left){
    clockcheck();
    for(int t:ts){
        left&=~profileTest(ids,t,pos,left);
        if(!left) return;
    }
    int k=0;
    for(int i=1;i<6;i++) if(pool[ids[i]].n>pool[ids[k]].n) k=i;
    int old=ids[k];
    if(pool[old].n==1){
        printf("COUNTEREXAMPLE q=%d pos=%d h=%d (a,b,delta):",Q,pos,__builtin_ctz(left));
        for(auto j:ids){auto &v=pool[j];printf(" (%d,%d,%d)",v.a,v.b,v.d);}
        puts("");fflush(stdout);exit(0);
    }
    ++splits;
    ids[k]=pool[old].l;refine(ids,pos,left);
    ids[k]=pool[old].r;refine(ids,pos,left);
    ids[k]=old;
}
void box(A lo,A hi){
    clockcheck();
    // Within each order the deficits can be sorted in decreasing order.
    // Intersect this box with the capacity budget, retaining integer bounds.
    for(;;){
        A ol=lo,oh=hi;
        for(int i=1;i<6;i++) if(m[i]==m[i-1]) hi[i]=min(hi[i],hi[i-1]);
        for(int i=4;i>=0;i--) if(m[i]==m[i+1]) lo[i]=max(lo[i],lo[i+1]);
        int sl=accumulate(lo.begin(),lo.end(),0),sh=accumulate(hi.begin(),hi.end(),0);
        if(sl>B||sh<B) return;
        for(int i=0;i<6;i++){
            int a=lo[i],b=hi[i];
            lo[i]=max(a,B-(sh-b));hi[i]=min(b,B-(sl-a));
            if(lo[i]>hi[i]) return;
        }
        if(lo==ol&&hi==oh) break;
    }
    ++boxes;W=hi;
    // Certifying the componentwise upper deficits certifies every smaller
    // deficit: delete copies in each fiber until its upper deficit is attained.
    Nodes ids;
    for(int i=0;i<6;i++) ids[i]=root[W[i]][m[i]][i==0];
    if(widthTest(0,7)||profileTest(ids,0,7,ALL)){++t0boxes;return;}
    U left=ALL;
    if(widthTest(Q/2,7)) left=0;
    else left&=~profileTest(ids,Q/2,7,left);
    if(!left){++halfboxes;return;}
    int over=accumulate(W.begin(),W.end(),0)-B;
    if(over<=20){
        bool success=true,refined=false;
        for(int pos:signs){
            U rem=left;
            for(int j=2;j<Q&&rem;j++){
                int t=ts[j];
                if(widthTest(t,pos)) rem=0;
                else rem&=~profileTest(ids,t,pos,rem);
            }
            if(rem){
                if(over){success=false;break;}
                refined=true;refine(ids,pos,rem);
            }
        }
        if(success){if(refined) ++exactboxes;else ++otherboxes;return;}
    }
    int k=0;
    for(int i=1;i<6;i++) if(hi[i]-lo[i]>hi[k]-lo[k]) k=i;
    assert(hi[k]>lo[k]);
    int mid=(hi[k]+lo[k])/2;
    A u=hi;u[k]=mid;box(lo,u);
    lo[k]=mid+1;box(lo,hi);
}
void searchOrders(){
    for(int l=0;l<6;l++){
        if(l && m[l]==m[l-1]) continue;
        for(int z=(B+5)/6;z<=B;z++){
            A lo{},hi;
            for(int i=0;i<6;i++) hi[i]=z-(i<l);
            lo[l]=hi[l]=z;
            box(lo,hi);
        }
    }
    ++completed;
    if(completed%50==0) status("Checkpoint");
}
void orders(int i,int maxm){
    if(i==nonzero){
        fill(m.begin()+i,m.end(),1);searchOrders();return;
    }
    for(int v=2;v<=maxm;v*=2){m[i]=v;orders(i+1,v);}
}
int main(){
    static_assert(sizeof(U)*8==Q);
    int nt=0,ns=0;ts[nt++]=0;
    for(int ord=2;ord<=Q;ord*=2) for(int j=1;j<ord;j+=2) ts[nt++]=j*(Q/ord);
    for(int s=1;s<64;s+=2) if(__builtin_popcount((unsigned)s)==3) signs[ns++]=s;
    assert(nt==Q&&ns==10);
    for(int t=0;t<Q;t++) for(int p=0;p<2;p++){
        U single[16]={};
        for(int h=0;h<Q;h++){
            int k=(-t*h)&31;
            if(k/16==p) single[k%16]|=U(1)<<h;
        }
        for(unsigned s=1;s<65536;s++) hit[t][p][s]=hit[t][p][s&(s-1)]|single[__builtin_ctz(s)];
    }
    for(int w=0;w<=B;w++) for(int M=1;M<=Q;M*=2) for(int pivot=0;pivot<=1;pivot++){
        vector<Node> a;
        for(int d=0;d<Q;d++){
            if(Q/gcd(d,Q)!=M || (pivot&&d!=(Q/M)%Q)) continue;
            int total=2*Q-2-w;
            for(int cap=max(0,total-(Q-1));cap<=total/2;cap++){
                Node n;n.a=cap;n.b=total-cap;n.d=d;
                for(int u=0;u<=n.a;u++) for(int y=0;y<=n.b;y++)
                    n.s[u+y]|=U(1)<<((d*y)&31);
                a.push_back(n);
                if(!d) break;
            }
        }
        assert(!a.empty());root[w][M][pivot]=tree(a,0,a.size());
    }
    for(nonzero=0;nonzero<=6;nonzero++){
        orders(0,Q);status("Exhausted entire stratum");
    }
    assert(completed==462);
    puts("q=32 complete: no counterexample for any capacities or labels.");
}
'''
with TemporaryDirectory() as td:
    p=Path(td)
    (p/"s.cpp").write_text(src)
    subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3",
                    str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    subprocess.run([str(p/"s")],check=True)
```
