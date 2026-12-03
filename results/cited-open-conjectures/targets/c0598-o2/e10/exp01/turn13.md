```python
from pathlib import Path
import tempfile, subprocess

# Cross-check the unverified order-24 branch without assuming that the
# 29 supplied 14-vertex cores are a complete census at raised capacity.
# Search for the forced rooted state directly, now with degree bound nine.
work = Path(tempfile.mkdtemp(prefix="p6-prefix-", dir=".")).resolve()
src = work / "prefix.cpp"
src.write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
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
    int z=f&g[u];if(l==1)return z;
    for(;z;z&=z-1)if(path(g,lo(z),f&~g[u],l-1))return true;
    return false;
}
bool p6(const G&g,int n){
    for(int u=0;u<n;++u)if(path(g,u,((1<<n)-1)^(1<<u),5))return true;
    return false;
}
struct Five{array<int,5>w;array<int,32> m{};};
vector<Five> sets5[16];
vector<int> bad[1024];
uint64_t low[64][64];
void init(){
    for(int id=0;id<1024;++id){
        G g{};int k=0;
        for(int i=1;i<5;++i)for(int j=0;j<i;++j,++k)if(id>>k&1)edge(g,i,j);
        for(int m=0;m<32;++m){
            G h=g;for(int z=m;z;z&=z-1)edge(h,5,lo(z));
            if(p6(h,6))bad[id].push_back(m);
        }
    }
    for(int t=0;t<64;++t)for(int m=0;m<64;++m)low[t][m&t]|=uint64_t(1)<<m;
    for(int n=6;n<=13;++n)for(int t=0;t<(1<<n);++t)if(pc(t)==5){
        Five a;int i=0;
        for(int z=t;z;z&=z-1)a.w[i++]=lo(z);
        for(int z=1;z<32;++z)a.m[z]=a.m[z&(z-1)]|1<<a.w[lo(z)];
        sets5[n].push_back(a);
    }
}
struct Rows{
    int n,blocks;
    array<uint64_t,128> R{};
    Rows(const G&g,int w):n(w),blocks(1<<(w-6)){
        fill(R.begin(),R.begin()+blocks,~uint64_t(0));
        for(auto&q:sets5[w]){
            int id=0,k=0;
            for(int i=1;i<5;++i)for(int j=0;j<i;++j,++k)id|=((g[q.w[i]]>>q.w[j])&1)<<k;
            int t=q.m[31],extra=(blocks-1)&~(t>>6);
            for(int s:bad[id]){
                int m=q.m[s];uint64_t keep=~low[t&63][m&63];
                for(int z=extra;;z=(z-1)&extra){R[z|(m>>6)]&=keep;if(!z)break;}
            }
        }
    }
    bool exists(int pos,int neg)const{
        if(pos&neg)return false;
        int av=(blocks-1)&~((pos|neg)>>6);
        uint64_t accept=low[(pos|neg)&63][pos&63];
        for(int z=av;;z=(z-1)&av){
            if(R[z|(pos>>6)]&accept)return true;
            if(!z)break;
        }
        return false;
    }
};
struct Search{
    int D,n,B,J,Y,U,nr;
    array<int,5>s;
    G opt{},grp{},mandatory{};
    Clock::time_point deadline;
    bool complete=true;
    long long nodes=0,pruned=0,leaves=0;
    set<G> seen,remaining;
    ostream& out;
    Search(int d,int b,int j,int y,int u,int sec,ostream&o):
        D(d),n(4+b+j+y+u),B(((1<<b)-1)<<4),J(((1<<j)-1)<<(4+b)),
        Y(((1<<y)-1)<<(4+b+j)),U(((1<<u)-1)<<(4+b+j+y)),nr((1<<n)-8),
        s{4,4+b,4+b+j,4+b+j+y,n},deadline(Clock::now()+chrono::seconds(sec)),out(o){
        G g{};edge(g,0,1);edge(g,1,2);
        for(int k=0;k<4;++k)for(int w=s[k];w<s[k+1];++w){
            grp[w]=k;edge(g,3,w);
            if(k<3)edge(g,2-k,w);
            if(k==3)for(int z=B;z;z&=z-1)edge(g,lo(z),w);
            opt[w]=((1<<w)-16)&~(k==3?B:0);
            if(k==1||k==2)opt[w]|=4;
            if(k==2)opt[w]|=2;
        }
        mandatory=g;
        for(int w=0;w<n;++w)if(pc(g[w])>D)return;
        if(!covered(g))rec(g,4);
    }
    bool covered(const G&g){
        for(int a=g[0]|1;a;a&=a-1)for(int b=g[1]|2;b;b&=b-1){
            int z=nr&~(g[lo(a)]|(a&-a)|g[lo(b)]|(b&-b));
            for(int c=g[2]|4;c;c&=c-1)if(!(z&~(g[lo(c)]|(c&-c))))return true;
        }
        return false;
    }
    // A row outside N[r] misses r. An unexposed vertex inside N(r)
    // has its mandatory neighbors and may only have its allowed hub type.
    // These are relaxations: no cumulative degree or completion is assumed.
    bool outside(const Rows&R,int w,int pos,int neg){
        if(R.exists(pos,neg|8))return true;
        int f=(1<<w)-1;
        for(int k=0;k<4;++k){
            int z=max(w,s[k]);if(z>=s[k+1])continue;
            int must=mandatory[z]&f;
            int can=(must|opt[z])&f;
            if(R.exists(pos|must,neg|(f&~can)))return true;
        }
        return false;
    }
    bool simple(const G&g,int w,const Rows&R){
        int f=(1<<w)-1;
        for(int z=B;z;z&=z-1){
            int a=lo(z),A=g[a]|(z&-z);
            int replies=B&~A;bool all=true;
            for(int b=replies;b&&all;b&=b-1){
                int u=lo(b);bool killed=false;
                for(int h:{0,1}){
                    int occ=(1<<h)|4|(1<<a);
                    if(((g[u]|(b&-b))&f&~(occ|g[h]|g[2]|g[a]))==0 &&
                       !outside(R,w,b&-b,occ)){killed=true;break;}
                }
                all=killed;
            }
            if(all)return true;
        }
        return false;
    }
    G canon(const G&g){
        G pi{},best=g;for(int a=0;a<n;++a)pi[a]=a;
        for(;;){
            G h{};for(int a=0;a<n;++a)for(int z=g[a];z;z&=z-1)h[pi[a]]|=1<<pi[lo(z)];
            best=min(best,h);
            int k=0;
            while(k<4&&!next_permutation(pi.begin()+s[k],pi.begin()+s[k+1]))++k;
            if(k==4)return best;
        }
    }
    void leaf(const G&g,const Rows&R){
        ++leaves;G key=canon(g);
        if(!seen.insert(key).second)return;
        // Full fixed point with safe outside arrival an immediate win.
        // Ordered cop triples permit the three universal move operators
        // to be evaluated separately, rather than forming their product.
        G P=g;
        for(int a=0;a<n;++a)P[a]|=1<<a;
        int f=(1<<n)-1,K=n*n*n;
        vector<int> outmask(1<<n,-1),win(K),rep(K),tmp(K),F(K);
        for(int a=0,k=0;a<n;++a)for(int b=0;b<n;++b)for(int c=0;c<n;++c,++k){
            int occ=1<<a|1<<b|1<<c;
            if(outmask[occ]<0){
                int z=0;
                for(int u=0;u<n;++u)if(R.exists(1<<u,occ|8))z|=1<<u;
                outmask[occ]=z;
            }
            win[k]=f&~(P[a]|P[b]|P[c]);
        }
        for(;;){
            for(int a=0,k=0;a<n;++a)for(int b=0;b<n;++b)for(int c=0;c<n;++c,++k){
                int z=outmask[1<<a|1<<b|1<<c];
                for(int m=win[k];m;m&=m-1)z|=P[lo(m)];
                rep[k]=z;
            }
            for(int step:{1,n,n*n}){
                for(int k=0;k<K;++k){
                    int p=k/step%n,base=k-p*step,m=f;
                    for(int e=P[p];e&&m;e&=e-1)m&=rep[base+lo(e)*step];
                    tmp[k]=m;
                }
                tmp.swap(rep);
            }
            for(int k=0;k<K;++k)F[k]=win[k]&rep[k];
            if(!(F[n+2]&8))return;
            if(F==win)break;
            win.swap(F);
        }
        remaining.insert(key);
        out<<D;
        for(int k=0;k<4;++k)out<<" "<<s[k+1]-s[k];
        for(int u=0;u<n;++u)out<<" "<<key[u];
        out<<"\n";out.flush();
    }
    void rec(const G&g,int w){
        if(!complete)return;
        if((++nodes&255)==0&&Clock::now()>deadline){complete=false;return;}
        if(w>=s[1] && (w==n || (w>=8&&w<=n-2))){
            Rows R(g,w);
            if(simple(g,w,R)){++pruned;return;}
            if(w==n){leaf(g,R);return;}
        }
        int prior=(1<<s[grp[w]])-1,lower=w==s[grp[w]]?0:g[w-1]&prior;
        int av=opt[w];
        for(int z=av;z;z&=z-1)if(pc(g[lo(z)])>=D)av^=z&-z;
        for(int m=av;;m=(m-1)&av){
            if(((g[w]|m)&prior)>=lower&&pc(g[w])+pc(m)<=D){
                G h=g;for(int z=m;z;z&=z-1)edge(h,w,lo(z));
                if(!covered(h)&&!p6(h,w+1))rec(h,w+1);
            }
            if(!m||!complete)break;
        }
    }
};
int main(int argc,char**argv){
    init();ofstream out(argv[1],ios::app);
    int d,b,j,y,u,sec;
    while(cin>>d>>b>>j>>y>>u>>sec){
        Search a(d,b,j,y,u,sec,out);
        cout<<d<<" "<<b<<" "<<j<<" "<<y<<" "<<u<<" "<<a.complete
            <<" "<<a.nodes<<" "<<a.pruned<<" "<<a.seen.size()<<" "<<a.remaining.size()<<endl;
    }
}
''')
exe = work / "prefix"
subprocess.run(["g++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
from itertools import product
from time import monotonic

# Budget separately by signature; do not equate timeouts with exclusions.
sigs = [(b,j,y,u) for b in range(2,8) for j in range(1,8) for y in range(1,8)
        for u in range(6) if b+j+y+u<=9]
assert len(sigs)==126
progress = work/"progress"
surv = work/"survivors"
t0 = monotonic()
done = 0
print("workspace",work,flush=True)
for sig in sorted(sigs,key=lambda s:(min(s[:3])>=2,sum(s),s)):
    left = 230-(monotonic()-t0)
    if left<2:
        break
    sec = min(5,max(1,int(left)-1))
    cmd = " ".join(map(str,(9,*sig,sec)))+"\n"
    p = subprocess.run([str(exe),str(surv)],input=cmd,text=True,capture_output=True,
                       check=True,timeout=sec+10)
    with progress.open("a") as f:
        f.write(p.stdout)
    row = list(map(int,p.stdout.split()))
    done += row[5]
    if not row[5] or row[-1]:
        print("D B J Y U complete nodes shift-prunes exact-game-orbits survivors:",*row,flush=True)
print("completed degree-nine signatures",done,"of",len(sigs),
      "attempted",len(progress.read_text().splitlines()),
      "fixed-point survivor records",len(surv.read_text().splitlines()))
```
