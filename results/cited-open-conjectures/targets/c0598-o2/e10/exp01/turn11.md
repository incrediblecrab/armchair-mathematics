```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using G=array<int,16>;
using Clock=chrono::steady_clock;
int pc(int m){return __builtin_popcount((unsigned)m);}
int lo(int m){return __builtin_ctz((unsigned)m);}
void edge(G&g,int a,int b){g[a]|=1<<b;g[b]|=1<<a;}
bool path(const G&g,int u,int f,int l){
    int z=f&g[u]; if(l==1)return z;
    for(;z;z&=z-1)if(path(g,lo(z),f&~g[u],l-1))return true;
    return false;
}
bool p6(const G&g,int n){
    for(int u=0;u<n;++u)if(path(g,u,((1<<n)-1)^(1<<u),5))return true;
    return false;
}
vector<int> bad[1024];
uint64_t lowbits[64][64];
struct Five{array<int,5> w;array<int,32> mask{};};
vector<Five> subsets[16];
void init(){
    for(int id=0;id<1024;++id){
        G g{};int k=0;
        for(int i=1;i<5;++i)for(int j=0;j<i;++j,++k)if(id>>k&1)edge(g,i,j);
        for(int s=0;s<32;++s){
            G h=g;
            for(int z=s;z;z&=z-1)edge(h,5,lo(z));
            if(p6(h,6))bad[id].push_back(s);
        }
    }
    for(int t=0;t<64;++t)for(int m=0;m<64;++m)lowbits[t][m&t]|=uint64_t(1)<<m;
    for(int n=8;n<=14;++n)for(int m=0;m<(1<<n);++m)if(pc(m)==5){
        Five a;int i=0;
        for(int z=m;z;z&=z-1)a.w[i++]=lo(z);
        for(int s=1;s<32;++s)a.mask[s]=a.mask[s&(s-1)]|1<<a.w[lo(s)];
        subsets[n].push_back(a);
    }
}
struct Result{int rank;bool simple;};
// Allow every P6-free row missing r simultaneously; no outside degree,
// capacity, row compatibility, order, or fold assumptions.
Result two(const G&g,int n,int B){
    int full=(1<<n)-1,blocks=1<<(n-6);
    vector<uint64_t> rows(blocks,lowbits[8][0]);
    for(auto &q:subsets[n]){
        int id=0,k=0;
        for(int i=1;i<5;++i)for(int j=0;j<i;++j,++k)
            id|=((g[q.w[i]]>>q.w[j])&1)<<k;
        int t=q.mask[31],extra=(blocks-1)&~(t>>6);
        for(int s:bad[id]){
            int m=q.mask[s];uint64_t keep=~lowbits[t&63][m&63];
            for(int z=extra;;z=(z-1)&extra){rows[z|(m>>6)]&=keep;if(!z)break;}
        }
    }
    G P=g;
    for(int u=0;u<n;++u)P[u]|=1<<u;
    vector<int> outside(1<<n,-1);
    auto outs=[&](int occ){
        int &val=outside[occ];if(val>=0)return val;
        val=0;
        int free=full&~(occ|8),hi=free>>6;
        for(int h=hi;;h=(h-1)&hi){
            uint64_t z=rows[h]&lowbits[occ&63][0];
            if(z){
                val|=h<<6;
                for(int u=0;u<6;++u)if(z&lowbits[1<<u][1<<u])val|=1<<u;
            }
            if(!h)break;
        }
        return val;
    };
    auto covers=[&](int a,int b,int c,int w){
        if(P[w]&~(P[a]|P[b]|P[c]))return false;
        return !(outs(1<<a|1<<b|1<<c)>>w&1);
    };
    // First try the two observed shifts. Then try EVERY pair of legal
    // simultaneous moves in the displayed graph, including passes.
    for(int z=B;z;z&=z-1){
        int a=lo(z),left=P[3]&~(P[0]|P[1]|P[a]);
        bool win=true;
        for(int w=left;w;w&=w-1)
            if(!covers(0,2,a,lo(w))&&!covers(1,2,a,lo(w))){win=false;break;}
        if(win)return {2,true};
    }
    for(int q=P[0];q;q&=q-1)for(int e=P[1];e;e&=e-1)for(int t=P[2];t;t&=t-1){
        int a=lo(q),b=lo(e),c=lo(t),left=P[3]&~(P[a]|P[b]|P[c]);
        if(!left)return {1,false};
        bool win=true;
        for(int w=left;w&&win;w&=w-1){
            bool done=false;
            for(int x=P[a];x&&!done;x&=x-1)for(int y=P[b];y&&!done;y&=y-1)
            for(int z=P[c];z&&!done;z&=z-1)done=covers(lo(x),lo(y),lo(z),lo(w));
            win=done;
        }
        if(win)return {2,false};
    }
    return {3,false};
}
struct Census{
    int D,n,B,Y,nr;
    array<int,5> s;
    G opt{},grp{};
    set<G> seen;
    long long simple=0,all=0,surv=0,nodes=0;
    array<long long,12> byX{},remain{};
    G example{};
    Clock::time_point deadline;
    bool complete=true;
    Census(int d,int b,int j,int y,int u,Clock::time_point end):
        D(d),n(4+b+j+y+u),B(((1<<b)-1)<<4),Y(((1<<y)-1)<<(4+b+j)),
        nr=(1<<n)-8),s{4,4+b,4+b+j,4+b+j+y,n},deadline(end){
        G g{};edge(g,0,1);edge(g,1,2);
        for(int k=0;k<4;++k)for(int w=s[k];w<s[k+1];++w){
            grp[w]=k;edge(g,3,w);
            if(k<3)edge(g,2-k,w);
            if(k==3)for(int z=B;z;z&=z-1)edge(g,lo(z),w);
            opt[w]=((1<<w)-16)&~(k==3?B:0);
            if(k==1||k==2)opt[w]|=4;
            if(k==2)opt[w]|=2;
        }
        for(int w=0;w<n;++w)if(pc(g[w])>D)return;
        if(!caught(g))rec(g,4);
    }
    bool caught(const G&g){
        for(int a=g[0]|1;a;a&=a-1)for(int b=g[1]|2;b;b&=b-1){
            int left=nr&~(g[lo(a)]|(a&-a)|g[lo(b)]|(b&-b));
            for(int c=g[2]|4;c;c&=c-1)if(!(left&~(g[lo(c)]|(c&-c))))return true;
        }
        return false;
    }
    void leaf(const G&g){
        G pi{},best=g;
        for(int a=0;a<n;++a)pi[a]=a;
        for(;;){
            G h{};
            for(int a=0;a<n;++a)for(int z=g[a];z;z&=z-1)h[pi[a]]|=1<<pi[lo(z)];
            best=min(best,h);
            int k=0;
            while(k<4&&!next_permutation(pi.begin()+s[k],pi.begin()+s[k+1]))++k;
            if(k==4)break;
        }
        if(!seen.insert(best).second)return;
        Result r=two(best,n,B);assert(r.rank!=1);
        bool escapes=r.rank>2;
        simple+=r.simple;all+=!escapes;surv+=escapes;
        if(escapes&&surv==1)example=best;
        int minX=1+s[2]-s[1],maxX=D-1-pc(best[1]&Y);
        for(int x=minX;x<=maxX;++x){++byX[x];remain[x]+=escapes;}
    }
    void rec(const G&g,int w){
        if(!complete)return;
        if((++nodes&4095)==0&&Clock::now()>deadline){complete=false;return;}
        if(w==n){leaf(g);return;}
        int prior=(1<<s[grp[w]])-1,lower=w==s[grp[w]]?0:g[w-1]&prior;
        int av=opt[w];
        for(int z=av;z;z&=z-1)if(pc(g[lo(z)])>=D)av^=z&-z;
        for(int m=av;;m=(m-1)&av){
            if(((g[w]|m)&prior)>=lower&&pc(g[w])+pc(m)<=D){
                G h=g;for(int z=m;z;z&=z-1)edge(h,w,lo(z));
                if(!caught(h)&&!p6(h,w+1))rec(h,w+1);
            }
            if(!m||!complete)break;
        }
    }
};
int main(){
    init();
    auto finish=Clock::now()+chrono::seconds(210);
    for(int d:{6,7,8}){
        array<long long,12> X{},R{};
        int signatures=0,finished=0;
        long long a=0,b=0,c=0;
        for(int B=2;B<=d-2;++B)for(int J=1;J<=d-B-1;++J)
        for(int Y=1;Y<=d-B-J;++Y)for(int U=0;U<=d-B-J-Y;++U){
            ++signatures;
            if(Clock::now()>finish)continue;
            Census z(d,B,J,Y,U,min(finish,Clock::now()+chrono::seconds(18)));
            finished+=z.complete;
            if(d==8&&(!z.complete||z.surv||z.seen.size()>0))
                cout<<"B J Y U = "<<B<<" "<<J<<" "<<Y<<" "<<U
                    <<" complete="<<z.complete<<" stars="<<z.seen.size()
                    <<" simple="<<z.simple<<" two-step="<<z.all<<" survive="<<z.surv<<"\n";
            if(z.surv){
                cout<<"first survivor masks:";
                for(int i=0;i<z.n;++i)cout<<" "<<z.example[i];
                cout<<"\n";
            }
            a+=z.seen.size();b+=z.all;c+=z.simple;
            for(int i=1;i<d;++i){X[i]+=z.byX[i];R[i]+=z.remain[i];}
        }
        cout<<"degree "<<d<<" signatures completed "<<finished<<"/"<<signatures
            <<" stars, simple-shift kills, all two-move kills "<<a<<" "<<c<<" "<<b<<"\n";
        for(int i=1;i<d;++i)cout<<"X="<<i<<" compatible stars="<<X[i]<<" remaining="<<R[i]<<"\n";
        if(d<=7)assert(finished==signatures&&a==(d==6?4:186)&&b==a);
    }
}
'''
source = source.replace("nr=(1<<n)-8),s{", "nr((1<<n)-8),s{")
with TemporaryDirectory(prefix="p6-two-ply-") as directory:
    p = Path(directory)
    (p/"search.cpp").write_text(source)
    subprocess.run(["g++","-O3","-std=c++17",str(p/"search.cpp"),"-o",str(p/"search")],check=True)
    print(subprocess.run([str(p/"search")],check=True,capture_output=True,text=True,timeout=240).stdout)
```
