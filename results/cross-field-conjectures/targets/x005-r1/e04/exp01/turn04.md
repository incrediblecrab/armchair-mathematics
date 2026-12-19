```python
import os, shutil, subprocess, tempfile, hashlib, time
from pathlib import Path

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <map>
#include <set>
#include <vector>
using namespace std;
using L = vector<int>;
const int TERM=32767;
int o[8], past[9], future_[9], domain_[9], key_[8], sub[16], live_[16];
long long total, doms, triples, updates, samegap, multih, retired, rejected, hist[17];
FILE *archive;
map<L,L> cache_;
int bit(int h){return 1<<h;}
L norm(L a){sort(a.begin(),a.end()); a.erase(unique(a.begin(),a.end()),a.end()); return a;}
const L& gap(L g){
    g=norm(g);
    auto it=cache_.find(g); if(it!=cache_.end()) return it->second;
    L a=g; set<int> seen(g.begin(),g.end());
    for(size_t i=0;i<a.size();i++) for(size_t j=0;j<i;j++)
        for(int x:{a[i]|a[j],a[i]&a[j]}) if(seen.insert(x).second) a.push_back(x);
    sort(a.begin(),a.end());
    return cache_.emplace(g,a).first->second;
}
int pre(int W,int c,int d){
    int z=0;
    for(int h=0;h<16;h++) if((d&bit(h)) && (W&bit(h|c))) z|=bit(h);
    return z;
}
int image(int H,int c){
    int r=0;
    while(H){int h=__builtin_ctz(H); H&=H-1; r|=bit(h|c);}
    return r;
}
struct N {int stage,c,F,W,allowed,x[2]={-1,-1};};
void fail(const char* why,int t,int q,int h,int u){
    printf("DISCREPANCY %s word=",why);
    for(int a:o) printf("%d",a+1);
    printf(" key="); for(int k:key_)printf("%04x,",k);
    printf(" src=%d bit=%d actual=%d dst=%d\n",t,q,h,u); fflush(stdout); exit(1);
}
void u16(int x){fputc(x&255,archive);fputc((x>>8)&255,archive);}
void profile(const array<const L*,9>& gaps){
    total++;
    vector<N> v;
    int R=1,start=-1,wide=0;
    for(int i=0;i<=8;i++){
        for(int W:*gaps[i]){
            if(i==0 && (W&1)) start=v.size();
            v.push_back({2*i,0,future_[i],W,R&W&live_[future_[i]]});
        }
        if(i==8) break;
        int c=1<<o[i], W=0;
        for(int h=0;h<16;h++)
            if((h&c) && (domain_[i+1]&bit(h)) && (key_[i]&bit(h&~c))) W|=bit(h);
        int hit=image(R,c)&W;
        v.push_back({2*i+1,c,future_[i+1],W,hit&live_[future_[i+1]]});
        R|=hit;
    }
    assert(start>=0);
    int worst=-1;
    for(int t=0;t<(int)v.size();t++){
        N& n=v[t]; int maxima=0;
        for(int h=0;h<16;h++) if(n.allowed&bit(h)){
            bool maximal=true;
            for(int j=h+1;j<16;j++) if((n.allowed&bit(j)) && (j&h)==h){maximal=false;break;}
            if(maximal){
                if(maxima<2)n.x[maxima]=h;
                maxima++;
            }
        }
        if(maxima>wide){wide=maxima;worst=t;}
    }
    hist[wide]++;
    if(wide>2){
        if(!rejected){
            printf("first profile outside this domination rule: word=");
            for(int a:o)printf("%d",a+1);
            printf(" key=");for(int k:key_)printf("%04x,",k);
            printf(" stage=%d W=%04x mask-family=%04x width=%d\n",
                   v[worst].stage,v[worst].W,v[worst].allowed,wide);
        }
        rejected++;return;
    }
    doms++;
    // Freeze the witness and output table BEFORE reachability. No actual
    // history is available to this construction of the edge updates.
    int n=v.size();
    vector<signed char> delta(2*n*n,-1);
    for(int t=0;t<n;t++) for(int b=0;b<2;b++){
        int x=v[t].x[b]; if(x<0)continue;
        if(!(v[t].W&bit(x)))fail("witness outside W",t,b,x,-1);
        for(int u=0;u<n;u++){
            if(v[u].stage<v[t].stage || (v[u].stage==v[t].stage && v[t].c))continue;
            int y=x|v[u].c;
            if(!(v[u].W&bit(y)))continue;
            int out=0;
            if((y|v[u].F)==15){
                if(v[u].x[0]<0 || (v[u].x[0]&y)!=y)out=1;
                if(v[u].x[out]<0 || (v[u].x[out]&y)!=y)
                    fail("undominated successor witness",t,b,x,u);
            }
            delta[(2*t+b)*n+u]=out;
        }
    }
    // Independent replay; enumerate all legal successor TYPES including
    // self-type edges. Membership uses the original colored entry keys.
    vector<array<int,2>> seen(n,{0,0});
    deque<array<int,3>> todo;
    todo.push_back({start,0,0});seen[start][0]=1;
    while(!todo.empty()){
        auto [t,b,h]=todo.front();todo.pop_front();triples++;
        const N& a=v[t];
        if(h==15)fail("full mask at source",t,b,h,-1);
        if((h|a.F)!=15)fail("dead triple not retired",t,b,h,-1);
        int x=a.x[b];
        if(x<0 || (x&h)!=h || !(a.W&bit(x)))fail("live witness",t,b,h,-1);
        for(int u=0;u<n;u++){
            const N& d=v[u];
            if(d.stage<a.stage || (a.stage==d.stage && d.c))continue;
            bool accept=d.c ? bool(key_[d.stage/2]&bit(x)) : bool(d.W&bit(x));
            int out=delta[(2*t+b)*n+u];
            if(accept!=(out>=0))fail("eligible edge coverage",t,b,h,u);
            if(!accept)continue;
            updates++;
            if(d.stage==a.stage)samegap++;
            int k=h|d.c;
            if(k==15)fail("reachable full mask",t,b,h,u);
            if(!(d.W&bit(k)))fail("actual successor not winning",t,b,h,u);
            if((k|d.F)!=15){retired++;continue;}
            if(d.x[out]<0 || (d.x[out]&(x|d.c))!=(x|d.c) || (d.x[out]&k)!=k)
                fail("successor domination in replay",t,b,h,u);
            if(!(seen[u][out]&bit(k))){
                seen[u][out]|=bit(k);todo.push_back({u,out,k});
            }
        }
    }
    for(auto P:seen)for(int H:P)if(H&(H-1))multih++;
    // Retain a reconstructible certificate. Delta is the first dominating
    // output slot, or zero when the successor witness is irrevocably safe.
    for(int a:o)fputc(a,archive);
    for(int k:key_)u16(k);
    u16(n);
    for(const N& a:v) fputc((a.x[0]+1)*16+(a.x[1]+1),archive);
}
void rec(int i,L gens,array<const L*,9>& gaps){
    auto &G=gap(gens);gaps[i]=&G;
    if(!i){profile(gaps);return;}
    int d=domain_[i-1], c=1<<o[i-1];
    L T;for(int W:G)T.push_back(pre(W,c,d));
    for(int &g:gens)g&=d;
    gens=norm(gens); gens.push_back(0);
    for(int t:norm(T)){key_[i-1]=t;gens.back()=t;rec(i-1,gens,gaps);}
}
void orders(int i,int next,int* counts){
    if(i==8){
        past[0]=future_[8]=0;
        for(int j=0;j<8;j++){
            past[j+1]=past[j]|(1<<o[j]);
            future_[7-j]=future_[8-j]|(1<<o[7-j]);
        }
        for(int j=0;j<=8;j++)domain_[j]=sub[past[j]];
        array<const L*,9> G;rec(8,{TERM},G);return;
    }
    for(int a=0;a<min(4,next+1);a++)if(counts[a]<2){
        o[i]=a;counts[a]++;orders(i+1,max(next,a+1),counts);counts[a]--;
    }
}
int main(int argc,char**argv){
    archive=fopen(argv[1],"wb");assert(archive);
    for(int p=0;p<16;p++)for(int h=0;h<16;h++){
        if((p&h)==h)sub[p]|=bit(h);
        if((h|p)==15 && h!=15)live_[p]|=bit(h);
    }
    int counts[4]={};orders(0,0,counts);fclose(archive);
    printf("profiles=%lld domination certificates replayed=%lld remaining=%lld\n",total,doms,rejected);
    printf("width histogram:");for(int i=0;i<17;i++)if(hist[i])printf(" %d:%lld",i,hist[i]);
    printf("\nlive triples=%lld actual transitions=%lld same-gap=%lld retired endpoints=%lld multi-history type/bits=%lld\n",
           triples,updates,samegap,retired,multih);
    assert(total==111869 && doms+rejected==total);
}
'''
compiler = shutil.which("g++") or shutil.which("clang++")
if not compiler:
    print("C++ compiler unavailable; native batch not run")
else:
    with tempfile.TemporaryDirectory() as td:
        p = Path(td)
        (p/"audit.cc").write_text(cpp, encoding="ascii")
        subprocess.run([compiler,"-std=c++17","-O2",str(p/"audit.cc"),"-o",str(p/"audit")],check=True)
        ts=time.monotonic()
        subprocess.run([str(p/"audit"),str(p/"dom.bin")],check=True,timeout=275)
        data=(p/"dom.bin").read_bytes()
        print("retained certificate bytes:",len(data),"sha256:",hashlib.sha256(data).hexdigest(),
              "native seconds:",round(time.monotonic()-ts,2))
```
