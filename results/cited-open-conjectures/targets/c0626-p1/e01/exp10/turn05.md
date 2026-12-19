```python
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil, subprocess, time

# Close the b=2,3,4 cases together. Put H=G+C_q, appending 1 to
# encode the length. It suffices to show that any 6q-6 terms on this
# support have a nonempty H-zero: its length is jq, 1<=j<=5.
# With b=2,3,4 available units of padding, either j+b>=5 or the
# padding interval [0,b] grows to [0,b+j]. In the latter case at
# least 6q-6 terms remain for the next application.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_set>
#include <vector>
using namespace std;
using C=array<int,14>;
int q,m,L,p,T,lim,roots=0,rankcuts=0,completecuts=0;
long long nodes=0,quota=0,paircuts=0;
auto start=chrono::steady_clock::now();
unordered_set<uint64_t> seen;

uint64_t key(const C& c){
    uint64_t best=~uint64_t(0);
    for(int s=0;s<2;s++){
        int a[7];
        for(int i=0;i<7;i++)a[i]=16*c[i+7*s]+c[i+7*(1-s)];
        sort(a+1,a+4);sort(a+4,a+6);
        uint64_t k=0;
        for(int z:a)k=(k<<8)|z;
        best=min(best,k);
    }
    return best;
}
int binary(int i){ // sum of m copies, in H[2]=F_2^5
    int j=i%7;
    return 16|((int(i>=7)^((m&1)&&j==6))<<3)|
           (j==6?7:(j>=1&&j<=3?1<<(j-1):0));
}
struct Case{
    C base{};
    int span[32]{},cl[14]{},dim=0;
    bool add(int i){
        int z=binary(i);
        if(span[z])return false;
        int old[32];copy(span,span+32,old);
        for(int x=0;x<32;x++)if(old[x])span[x^z]=1;
        dim++;base[i]=m;return true;
    }
    void classes(){
        for(int i=0;i<14;i++){
            int z=binary(i),k=z;
            for(int x=0;x<32;x++)if(span[x])k=min(k,x^z);
            cl[i]=k;
        }
    }
    bool quick(const C& c){
        // If at least T=D(pH)-1 disjoint p-identical blocks exist,
        // either they contain a zero, or their subset sums fill pH
        // (append an arbitrary target's negative to a zero-free
        // sequence of length D(pH)-1). In the latter case Olson in
        // H/pH=C_p^7 finishes, since L-p*T=7(p-1)+1.
        // On this branch bound the maximum length when <=T-1 blocks
        // are available, taking the biggest per-column marginal gains.
        if(q==12){
            int len=0,full=0,extra[3]{};
            for(int k:c){
                int z=min(k,p-1);
                len+=z;full+=(k-z)/p;extra[(k-z)%p]++;
            }
            int r=T-1;
            int k=min(r,full);len+=p*k;r-=k;
            for(int g=p-1;g>0;g--){
                k=min(r,extra[g]);len+=g*k;r-=k;
            }
            if(len<L){quota++;return true;}
        } else {
            // Reserve the independent m-blocks. For odd m their
            // binary sums equal their individual terms modulo 2.
            // Pair equal nonzero cosets modulo their span, discard
            // odd leftovers, and apply Olson in C_m^7 to the blocks.
            int num[32]{},loss=0;
            for(int i=0;i<14;i++)num[cl[i]]+=c[i]-base[i];
            for(int z=1;z<32;z++)loss+=(num[z]+1)/2;
            if(loss<=(5-dim)*m){paircuts++;return true;}
        }
        return false;
    }
};
struct Oracle{
    C c{},w{};
    int cap[7],x[7],n[6],t;
    bool dfs(int i,int len,int lo,int hi){
        if(i==6){
            int z=(q-len%q)%q;
            if(!len&&!z)z=q;
            for(;z<=cap[0]&&len+z<=5*q;z+=q){
                int low=lo+max(0,z-c[0]), high=hi+min(z,c[7]);
                int add=((t&1)*m-low)%q;if(add<0)add+=q;
                if(low+add>high)continue;
                x[0]=z;
                for(int j=0;j<7;j++){
                    int y=max(0,x[j]-c[j]),h=min(x[j],c[j+7]);
                    int v=min(add,h-y);add-=v;y+=v;
                    w[j+7]=y;w[j]=x[j]-y;
                }
                int l=0,col=0,u=w[6]+w[13];
                for(int j=0;j<14;j++){
                    if(w[j]<0||w[j]>c[j])abort();
                    l+=w[j];if(j>=7)col+=w[j];
                }
                if(l==0||l%q||l>5*q||(col+m*u)%q||add)abort();
                for(int j=1;j<=5;j++)if((w[j]+w[j+7]+u)%n[j])abort();
                return true;
            }
            return false;
        }
        for(int z=(n[i]-t%n[i])%n[i];z<=cap[i]&&len+z<=5*q;z+=n[i]){
            x[i]=z;
            if(dfs(i+1,len+z,lo+max(0,z-c[i]),hi+min(z,c[i+7])))return true;
        }
        return false;
    }
    bool run(const C& box,const C& base,int shave){
        for(int j=0;j<14;j++)c[j]=max(base[j],box[j]-shave);
        for(int j=0;j<7;j++)cap[j]=c[j]+c[j+7];
        for(int j=1;j<=5;j++)n[j]=j<=3?q:m;
        for(t=0;t<=cap[6];t++){
            x[6]=t;
            if(dfs(1,t,max(0,t-c[6]),min(t,c[13])))return true;
        }
        return false;
    }
};
bool visit(const C& c,int sum,Case& ca){
    if((nodes&4095)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>lim){
        printf("PARTIAL q=%d complete roots=%d nodes=%lld quota=%lld pair=%lld\n",
               q,roots,nodes,quota,paircuts);exit(0);
    }
    uint64_t k=key(c);
    if(seen.count(k))return false;
    nodes++;
    if(!ca.quick(c)){
        Oracle o;
        if(!o.run(c,ca.base,0)){
            int excess=sum-L;C a=c;
            for(int i=0;i<14;i++){
                int d=min(excess,a[i]-ca.base[i]);a[i]-=d;excess-=d;
            }
            if(excess||o.run(a,ca.base,0))abort();
            printf("RESIDUAL HOLE, NOT a conjecture counterexample: q=%d",q);
            for(int i:a)printf(" %d",i);puts("");return true;
        }
        C w=o.w;
        int l=0,h=q,slack=sum-L;
        while(h-l>1){
            int v=(h+l)/2;
            if(o.run(c,ca.base,v)){l=v;w=o.w;}else h=v;
        }
        for(int i=0;i<14;i++)if(w[i]>ca.base[i]&&c[i]-w[i]+1<=slack){
            C a=c;a[i]=w[i]-1;
            if(visit(a,sum-c[i]+a[i],ca))return true;
        }
    }
    if(seen.size()>=1500000)seen.clear();
    seen.insert(k);return false;
}
int main(int argc,char**argv){
    q=atoi(argv[1]);lim=atoi(argv[2]);m=q/2;L=6*q-6;
    p=q==12?3:m;T=q==12?17:5;
    if(L-p*T!=7*(p-1)+1)abort();
    unordered_set<uint64_t> done;
    // At length L a q-identical block already suffices. Enumerate
    // exactly which entries are >=m, not just inclusive upper boxes.
    for(int d=0;d<=14;d++)for(int s=0;s<(1<<14);s++){
        if(__builtin_popcount((unsigned)s)!=d)continue;
        C c;int sum=0;
        for(int i=0;i<14;i++){c[i]=(s>>i&1)?q-1:m-1;sum+=c[i];}
        if(sum<L||!done.insert(key(c)).second)continue;
        Case ca;ca.span[0]=1;bool indep=true;
        for(int i=0;i<14;i++)if((s>>i&1)&&!ca.add(i)){indep=false;break;}
        if(!indep){rankcuts++;continue;}
        if(q!=12&&d==5){completecuts++;continue;}
        ca.classes();
        if(visit(c,sum,ca))return 0;
        roots++;
    }
    printf("PROVED restricted D<=%d for q=%d: roots=%d dependent=%d complete=%d nodes=%lld quota=%lld pair=%lld\n",
           L,q,roots,rankcuts,completecuts,nodes,quota,paircuts);
}
'''
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if compiler:
    with TemporaryDirectory() as td:
        path = Path(td)
        (path/"d.cpp").write_text(src)
        subprocess.run([compiler,"-O3","-std=c++17",str(path/"d.cpp"),"-o",str(path/"d")],check=True)
        end=time.monotonic()+279
        for q,cap in [(10,75),(14,118),(12,260)]:
            s=min(cap,int(end-time.monotonic())-3)
            if s>0:
                subprocess.run([str(path/"d"),str(q),str(s)],timeout=s+3,check=True)
# Sharp controls, one term below the proposed test length, in this very support.
from math import comb
for q in (8,10,12,14,16):
    A=(5*q-1,q-1,q-1,q-1,q//2-1,q//2-1,0)
    B=(q-1,0,0,0,0,0,0)
    assert sum(A+B)==10*q-7
    # Each nonzero basis coordinate has fewer copies than its order.
    print("q,control length,indexed N_5q before/after adding one zero:",
          q,sum(A+B),comb(A[0],5*q),comb(A[0]+1,5*q))
```
