```python
from pathlib import Path
from tempfile import mkdtemp
import subprocess
from time import monotonic

work = Path(mkdtemp(prefix="p6-inc-",dir=".")).resolve()
source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using G=array<int,16>;
using Row=array<uint64_t,128>;
using Clock=chrono::steady_clock;
int lo(int m){return __builtin_ctz((unsigned)m);}
int pc(int m){return __builtin_popcount((unsigned)m);}
void edge(G&g,int a,int b){g[a]|=1<<b;g[b]|=1<<a;}
bool path(const G&g,int u,int f,int l){
    int z=f&g[u];if(l==1)return z;
    for(;z;z&=z-1)if(path(g,lo(z),f&~g[u],l-1))return true;
    return false;
}
struct Five{array<int,5>w;array<int,32> masks;};
vector<Five> tab[14];
vector<int> bad[1024];
uint64_t low[64][64];
void init(){
    for(int t=0;t<64;++t)for(int m=0;m<64;++m)low[t][m&t]|=uint64_t(1)<<m;
    for(int id=0;id<1024;++id){
        G g{};int k=0;
        for(int i=1;i<5;++i)for(int j=0;j<i;++j,++k)if(id>>k&1)edge(g,i,j);
        for(int s=0;s<32;++s){
            G h=g;
            for(int z=s;z;z&=z-1)edge(h,5,lo(z));
            for(int a=0;a<6;++a)if(path(h,a,63^(1<<a),5)){bad[id].push_back(s);break;}
        }
    }
    for(int n=5;n<=13;++n)for(int s=0;s<(1<<(n-1));++s)if(pc(s)==4){
        Five a{};int k=0;
        for(int z=s;z;z&=z-1)a.w[k++]=lo(z);
        a.w[4]=n-1;
        for(int m=1;m<32;++m)a.masks[m]=a.masks[m&(m-1)]|1<<a.w[lo(m)];
        tab[n].push_back(a);
    }
}
// R holds all P6-free one-vertex extensions of the current prefix.
// A newly forbidden row must put the newest old vertex on the bad P6.
void extend(const G&g,int n,const Row&old,Row&R){
    int blocks=1<<max(0,n-6);
    if(n<=6){
        int shift=1<<(n-1);
        R[0]=old[0]|(old[0]<<shift);
    }else{
        copy_n(old.begin(),blocks/2,R.begin());
        copy_n(old.begin(),blocks/2,R.begin()+blocks/2);
    }
    for(auto&q:tab[n]){
        int id=0,k=0;
        for(int i=1;i<5;++i)for(int j=0;j<i;++j,++k)id|=((g[q.w[i]]>>q.w[j])&1)<<k;
        if(bad[id].empty())continue;
        int t=q.masks[31],extra=(blocks-1)&~(t>>6);
        for(int s:bad[id]){
            int m=q.masks[s];uint64_t keep=~low[t&63][m&63];
            for(int z=extra;;z=(z-1)&extra){R[z|(m>>6)]&=keep;if(!z)break;}
        }
    }
}
bool exists(const Row&R,int w,int pos,int neg){
    if(pos&neg)return false;
    int av=((1<<max(0,w-6))-1)&~((pos|neg)>>6);
    uint64_t accept=low[(pos|neg)&63][pos&63];
    for(int z=av;;z=(z-1)&av){
        if(R[z|(pos>>6)]&accept)return true;
        if(!z)break;
    }
    return false;
}
struct Search{
    int D,n,B,nr;
    array<int,4> count,groupmask{};
    G grp{},begin{},opt{},mandatory{},permit{};
    long long nodes=0,shift=0,other=0,leaves=0,forever=0;
    Clock::time_point end;
    bool complete=true;
    vector<int> example;
    Search(int d,int b,int j,int y,int u,int sec):
        D(d),n(4+b+j+y+u),B(((1<<b)-1)<<4),nr((1<<n)-8),count{b,j,y,u},
        end(Clock::now()+chrono::seconds(sec)){
        vector<int> order{1,2,3};
        stable_sort(order.begin(),order.end(),[&](int a,int k){return count[a]<count[k];});
        order.insert(order.begin(),0);
        int next=4;
        for(int k:order){int start=next;
            for(int a=0;a<count[k];++a,++next){
                grp[next]=k;begin[next]=start;groupmask[k]|=1<<next;
            }
        }
        G g{};edge(g,0,1);edge(g,1,2);
        for(int w=4;w<n;++w){
            int k=grp[w];edge(g,3,w);
            if(k<3)edge(g,2-k,w);
            if(k==3)for(int z=B;z;z&=z-1)edge(g,lo(z),w);
            opt[w]=((1<<w)-16)&~(k==3?B:0);
            if(k==1||k==2)opt[w]|=4;
            if(k==2)opt[w]|=2;
        }
        mandatory=g;
        for(int a=0;a<n;++a)if(pc(g[a])>D)return;
        for(int a=4;a<n;++a)permit[a]=g[a]|opt[a];
        Row R{};R[0]=65535; // all extensions of the four fixed roots
        if(!caught(g))rec(g,4,R);
    }
    bool caught(const G&g){
        for(int a=g[0]|1;a;a&=a-1)for(int b=g[1]|2;b;b&=b-1){
            int z=nr&~(g[lo(a)]|(a&-a)|g[lo(b)]|(b&-b));
            for(int c=g[2]|4;c;c&=c-1)if(!(z&~(g[lo(c)]|(c&-c))))return true;
        }
        return false;
    }
    bool outside(const Row&R,int w,int pos,int neg){
        if(exists(R,w,pos,neg|8))return true;
        int f=(1<<w)-1;
        for(int k=0;k<4;++k){
            int z=groupmask[k]&~f;if(!z)continue;
            int a=lo(z);
            if(exists(R,w,pos|(mandatory[a]&f),neg|(f&~permit[a])))return true;
        }
        return false;
    }
    bool kill(const G&g,const Row&R,int w,bool wide){
        int f=(1<<w)-1;
        G P=g;
        for(int a=0;a<w;++a)P[a]=(g[a]|1<<a)&f;
        auto covers=[&](int a,int b,int c,int t){
            return !(P[t]&~(P[a]|P[b]|P[c]))&&!outside(R,w,1<<t,1<<a|1<<b|1<<c);
        };
        for(int z=B;z;z&=z-1){
            int a=lo(z);bool win=true;
            for(int b=B&~P[a];b&&win;b&=b-1){
                int t=lo(b);bool ok=covers(0,2,a,t)||covers(1,2,a,t);
                if(!ok&&wide){
                    for(int e=P[0];e&&!ok;e&=e-1)for(int s=P[1];s&&!ok;s&=s-1)
                    for(int k=P[a];k&&!ok;k&=k-1)ok=covers(lo(e),lo(s),lo(k),t);
                }
                win=ok;
            }
            if(win)return true;
        }
        return false;
    }
    bool survives(const G&g,const Row&R){
        G P=g;
        int f=(1<<n)-1,K=n*n*n;
        for(int a=0;a<n;++a)P[a]|=1<<a;
        vector<int> out(1<<n,-1),win(K),rep(K),tmp(K),F(K);
        for(int a=0,k=0;a<n;++a)for(int b=0;b<n;++b)for(int c=0;c<n;++c,++k){
            int occ=1<<a|1<<b|1<<c;
            if(out[occ]<0){
                int z=0;
                for(int u=0;u<n;++u)if(exists(R,n,1<<u,occ|8))z|=1<<u;
                out[occ]=z;
            }
            win[k]=f&~(P[a]|P[b]|P[c]);
        }
        for(;;){
            for(int a=0,k=0;a<n;++a)for(int b=0;b<n;++b)for(int c=0;c<n;++c,++k){
                int z=out[1<<a|1<<b|1<<c];
                for(int m=win[k];m;m&=m-1)z|=P[lo(m)];
                rep[k]=z;
            }
            for(int step:{1,n,n*n}){
                for(int k=0;k<K;++k){
                    int a=k/step%n,base=k-a*step,m=f;
                    for(int t=P[a];t&&m;t&=t-1)m&=rep[base+lo(t)*step];
                    tmp[k]=m;
                }
                rep.swap(tmp);
            }
            for(int k=0;k<K;++k)F[k]=win[k]&rep[k];
            if(!(F[n+2]&8))return false;
            if(F==win)return true;
            win.swap(F);
        }
    }
    void rec(const G&g,int w,const Row&R){
        if(!complete)return;
        if((++nodes&255)==0&&Clock::now()>end){complete=false;return;}
        if(w>=4+count[0]){
            if(kill(g,R,w,false)){++shift;return;}
            if((w==n||w==n-2)&&kill(g,R,w,true)){++other;return;}
        }
        if(w==n){
            ++leaves;
            if(survives(g,R)){
                ++forever;
                if(example.empty())example.assign(g.begin(),g.begin()+n);
            }
            return;
        }
        int f=(1<<w)-1,prior=(1<<begin[w])-1;
        int lower=w==begin[w]?0:g[w-1]&prior;
        int av=opt[w],must=g[w]&f;
        for(int z=av;z;z&=z-1)if(pc(g[lo(z)])>=D)av^=z&-z;
        for(int m=av;;m=(m-1)&av){
            int row=must|m;
            if(((row&prior)>=lower)&&pc(g[w])+pc(m)<=D&&(R[row>>6]>>(row&63)&1)){
                G h=g;for(int z=m;z;z&=z-1)edge(h,w,lo(z));
                if(!caught(h)){
                    Row next;extend(h,w+1,R,next);
                    rec(h,w+1,next);
                }
            }
            if(!m||!complete)break;
        }
    }
};
int main(){
    init();int d,b,j,y,u,s;
    while(cin>>d>>b>>j>>y>>u>>s){
        Search a(d,b,j,y,u,s);
        cout<<d<<" "<<b<<" "<<j<<" "<<y<<" "<<u<<" "<<a.complete<<" "<<a.nodes
            <<" "<<a.shift<<" "<<a.other<<" "<<a.leaves<<" "<<a.forever;
        for(int v:a.example)cout<<" "<<v;
        cout<<endl;
    }
}
'''
(work/"inc.cpp").write_text(source)
exe=work/"inc"
subprocess.run(["g++","-O3","-std=c++17",str(work/"inc.cpp"),"-o",str(exe)],check=True)
todo=[
(2,5,1,1),(2,2,4,1),(2,2,5,0),(2,3,3,1),(2,3,4,0),(2,4,2,1),
(2,4,3,0),(2,5,2,0),(3,2,4,0),(3,3,2,1),(3,3,3,0),(3,4,2,0),
(4,2,3,0),(4,3,2,0)]
print("workspace",work,flush=True)
print("D B J Y U complete nodes shift-prunes wider-prunes fixed-point leaves surviving leaves",flush=True)
t0=monotonic()
for k,s in enumerate(todo):
    budget=min(28,max(1,int((248-(monotonic()-t0))/(len(todo)-k))))
    data=" ".join(map(str,(9,*s,budget)))+"\n"
    p=subprocess.run([str(exe)],input=data,text=True,capture_output=True,check=True,timeout=budget+8)
    print(p.stdout.strip(),flush=True)
    with (work/"progress").open("a") as f: f.write(p.stdout)
```
