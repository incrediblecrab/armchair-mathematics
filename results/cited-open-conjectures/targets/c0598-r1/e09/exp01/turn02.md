```python
import os, shutil, subprocess, tempfile
from pathlib import Path

wd = Path(tempfile.mkdtemp(prefix="p7-anchor-", dir=".")).resolve()
print("audit directory:", wd.name, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using W=uint64_t;
using V=vector<int>;
using Clock=chrono::steady_clock;
int pc(int x){return __builtin_popcount((unsigned)x);}
int low(int x){return __builtin_ctz((unsigned)x);}
W one[32768];
uint32_t two[1024][32]; // Forbidden adjacent DISTINCT outsiders.
unsigned char projection[2048][2048]; // Used only for subsets of size <= 6.
int signature(const V &B,int s){
    int k=0,v=0;
    for(int i=s;i;i&=i-1)
        for(int j=i&(i-1);j;j&=j-1,k++)
            v|=((B[low(i)]>>low(j))&1)<<k;
    return v;
}
void setup(){
    V p={0,1,2,3,4,5,6};
    do{
        if(p[0]>p[6])continue;
        V B(7);
        for(int i=1;i<7;i++){
            int u=p[i-1],v=p[i]; B[u]|=1<<v;B[v]|=1<<u;
        }
        one[signature(B,63)]|=W(1)<<(B[6]&63);
        if(B[5]&64)two[signature(B,31)][B[5]&31]|=uint32_t(1)<<(B[6]&31);
    }while(next_permutation(p.begin(),p.end()));
    for(int s=1;s<2048;s++)if(pc(s)<=6){
        int b=s&-s;
        for(int t=0;t<2048;t++)
            projection[s][t]=2*projection[s^b][t]+!!(t&b);
    }
}
V seed(int m){
    V B(10);
    auto e=[&](int i,int j){B[i]|=1<<j;B[j]|=1<<i;};
    for(int i=0;i<5;i++)e(i,i+1);
    for(int i=0;i<4;i++){e(i,6+i);e(5,6+i);}
    int k=0;
    for(int i=6;i<10;i++)for(int j=i+1;j<10;j++,k++)if(m&(1<<k))e(i,j);
    return B;
}
V extend(V B,int a){
    int n=B.size();for(int i=0;i<n;i++)if(a&(1<<i))B[i]|=1<<n;
    B.push_back(a);return B;
}
V singles(const V&B,const V&live){
    int n=B.size(),N=1<<n;
    V T;
    for(int t=0;t<N;t++)if(live[t&1023])T.push_back(t);
    for(int s=0;s<N;s++)if(pc(s)==6){
        W bad=one[signature(B,s)];
        if(bad)T.erase(remove_if(T.begin(),T.end(),[&](int t){
            return (bad>>projection[s][t])&1;
        }),T.end());
    }
    return T;
}
struct Step{array<int,11> child{};int d=0;};
struct Rows{
    int n;
    vector<V> tuple[5];
    V id[5];
    vector<Step> layer[5];
    array<int,5> root;
    Rows(const V&B):n(B.size()){
        tuple[0]={{}};
        for(int k=1;k<=4;k++)for(auto t:tuple[k-1])
            for(int j=t.empty()?0:t.back();j<n;j++){
                V a=t;a.push_back(j);tuple[k].push_back(a);
            }
        for(int k=0;k<=4;k++){
            int pow=1;for(int j=0;j<k;j++)pow*=n;
            id[k].assign(pow,-1);
            for(int i=0;i<(int)tuple[k].size();i++)id[k][key(tuple[k][i])]=i;
        }
        for(int j=1;j<=4;j++){
            for(const V&r:tuple[j])for(const V&m:tuple[4-j]){
                Step st;int mask=B[r[0]]|(1<<r[0]);
                V tail(r.begin()+1,r.end());
                int off=id[j-1][key(tail)]*tuple[5-j].size();
                for(int b=mask;b;b&=b-1){
                    int q=low(b);V v=m;v.insert(lower_bound(v.begin(),v.end(),q),q);
                    st.child[st.d++]=off+id[5-j][key(v)];
                }
                layer[j].push_back(st);
            }
        }
        root[0]=id[4][key({0,1,2,3})];
        for(int i=0;i<4;i++){V c;for(int j=0;j<5;j++)if(j!=i)c.push_back(j);
            root[i+1]=id[4][key(c)];}
    }
    int key(const V&t){int v=0;for(int x:t)v=n*v+x;return v;}
};
struct Game{
    V B,T;int n,Q,w;vector<W> edge;
    Game(const V&b,const V&live):B(b),T(singles(b,live)),n(b.size()),Q(n+T.size()),
                                w((Q+63)/64),edge(Q*w){
        for(int i=0;i<n;i++)edge[i*w]=B[i];
        for(int k=0;k<(int)T.size();k++){
            int q=n+k;
            for(int l=0;l<(int)T.size();l++)set(q,n+l);
            edge[q*w]|=T[k];
            for(int b=T[k];b;b&=b-1)set(low(b),q);
        }
        vector<W> groups(32*w),ban(w);
        for(int s=0;s<(1<<n);s++)if(pc(s)==5){
            auto bad=two[signature(B,s)];
            if(none_of(bad,bad+32,[](uint32_t x){return x!=0;}))continue;
            fill(groups.begin(),groups.end(),0);
            array<V,32> by;
            for(int k=0;k<(int)T.size();k++){
                int x=projection[s][T[k]],q=n+k;
                groups[x*w+q/64]|=W(1)<<(q%64);by[x].push_back(q);
            }
            for(int x=0;x<32;x++)if(bad[x]&&!by[x].empty()){
                fill(ban.begin(),ban.end(),0);
                for(uint32_t b=bad[x];b;b&=b-1){
                    int y=__builtin_ctz(b);
                    for(int i=0;i<w;i++)ban[i]|=groups[y*w+i];
                }
                for(int q:by[x])for(int i=0;i<w;i++)edge[q*w+i]&=~ban[i];
            }
        }
    }
    void set(int q,int p){edge[q*w+p/64]|=W(1)<<(p%64);}
    // Each stage moves one labelled cop to compute the universal intersection.
    // The robber gets ONE reply after all four stages, not four replies.
    int solve(bool verbose=false){
        Rows R(B);
        int h=R.tuple[4].size();vector<W>S(h*w),P(h*w),buf[2];
        for(int i=0;i<h;i++){
            int c=0,cover=0;
            for(int v:R.tuple[4][i]){c|=1<<v;cover|=B[v]|(1<<v);}
            S[i*w]=((1<<n)-1)&~cover;
            for(int k=0;k<(int)T.size();k++)if(!(T[k]&c)){
                int q=n+k; S[i*w+q/64]|=W(1)<<(q%64);
            }
        }
        auto flags=[&](){int f=0;for(int i=0;i<5;i++)
            f|=int((S[R.root[i]*w]>>(5+i))&1)<<i;return f;};
        if(verbose)printf("  rows=%d tokens=%d counts:",h,Q);
        for(;;){
            if(verbose){int h0=0;for(W x:S)h0+=__builtin_popcountll(x);printf(" %d",h0);}
            int f=flags();
            if(f!=31){if(verbose)printf(" flags=%d\n",f);return f;}
            P=S; // Equality is an unconditional pass by the actual vertex.
            for(int i=0;i<h;i++)for(int k=0;k<w;k++)
                for(W b=S[i*w+k];b;b&=b-1){
                    int q=64*k+__builtin_ctzll(b);
                    for(int l=0;l<w;l++)P[i*w+l]|=edge[q*w+l];
                }
            const W* in=P.data();
            for(int j=1;j<=4;j++){
                auto&out=buf[j%2];auto&steps=R.layer[j];
                out.resize(steps.size()*w);
                for(int i=0;i<(int)steps.size();i++){
                    auto&st=steps[i];W*v=out.data()+i*w;
                    copy_n(in+w*st.child[0],w,v);
                    for(int k=1;k<st.d;k++){
                        const W*u=in+w*st.child[k];for(int l=0;l<w;l++)v[l]&=u[l];
                    }
                }
                in=out.data();
            }
            bool changed=false;
            for(int i=0;i<h*w;i++){W v=S[i]&in[i];changed|=v!=S[i];S[i]=v;}
            if(!changed){if(verbose)printf(" flags=31 fp\n");return 31;}
        }
    }
};
int main(int argc,char**argv){
    setbuf(stdout,nullptr);setup();int m=atoi(argv[1]);V H=seed(m),live(1024,1);
    V T=singles(H,live);fill(live.begin(),live.end(),0);for(int a:T)live[a]=1;
    printf("m=%d admissible=%zu\n",m,T.size());
    auto start=Clock::now();
    for(int round=0;;round++){
        int n0=count(live.begin(),live.end(),1);
        int f=Game(H,live).solve(true);
        if(f!=31){printf("BASE LOSS final live=%d\n",n0);return 0;}
        V dead;
        for(int a:T)if(live[a]){
            V B=extend(H,a);int flags=Game(B,live).solve();
            if(flags!=31){dead.push_back(a);live[a]=0;}
        }
        printf("round=%d killed=%zu live=%d elapsed=%.2f\n",round,dead.size(),
               int(count(live.begin(),live.end(),1)),chrono::duration<double>(Clock::now()-start).count());
        printf("ordered eliminations:");for(int a:dead)printf(" %d",a);printf("\n");
        if(dead.empty()){printf("optimistic anchored fixed point; not a graph\n");return 0;}
    }
}
'''
(wd/"audit.cpp").write_text(src)
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if cc:
    subprocess.run([cc, "-O3", "-std=c++17", str(wd/"audit.cpp"), "-o", str(wd/"audit")], check=True)
    subprocess.run([str(wd/"audit"), "63"], check=True, timeout=275)
else:
    print("No C++ compiler; use numpy for the successive four universal intersections.")
```
