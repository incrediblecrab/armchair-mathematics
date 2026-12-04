```python
import os, shutil, subprocess, tempfile

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <utility>
#include <vector>
using namespace std;
using U=unsigned;
int a[13]={},p[5],w[5];
int idx(U b){return __builtin_ctz(b);}
int pop(U b){return __builtin_popcount(b);}
bool p6(int v,U left,int n){
    if(n==6) return true;
    U z=left&a[v], next=left&~a[v];
    for(;z;z&=z-1) if(p6(idx(z),next,n+1)) return true;
    return false;
}
bool bad(int n){
    U full=(1u<<n)-1;
    for(int s=0;s<n;s++) if(p6(s,full^(1u<<s),1)) return true;
    return false;
}
void add(int v,U nb){
    a[v]=nb;
    for(;nb;nb&=nb-1) a[idx(nb)]|=1u<<v;
}
void del(int v){
    for(U nb=a[v];nb;nb&=nb-1) a[idx(nb)]^=1u<<v;
    a[v]=0;
}
U component(int s,U allowed){
    U found=1u<<s, todo=found;
    while(todo){
        int v=idx(todo);todo&=todo-1;
        U z=allowed&a[v]&~found;found|=z;todo|=z;
    }
    return found;
}
bool hole(U allowed){
    for(U h=allowed;h;h=(h-1)&allowed){
        int k=pop(h);
        if(k<4||k>6) continue;
        U z=h;
        while(z && pop(h&a[idx(z)])==2) z&=z-1;
        if(!z && component(idx(h),h)==h) return true;
    }
    return false;
}
struct Rule {U req,forbid;};
void paths(int start,int v,int n,U left,U used,vector<Rule>& rules){
    if(n>=3 && start<v){
        U req=(1u<<start)|(1u<<v);
        rules.push_back({req,used^req});
    }
    if(n==5) return;
    for(U z=left&a[v];z;z&=z-1){
        int t=idx(z);
        paths(start,t,n+1,left&~a[v],used|(1u<<t),rules);
    }
}
vector<Rule> rules(U allowed){
    vector<Rule> rs;
    for(U z=allowed;z;z&=z-1){
        int s=idx(z);paths(s,s,1,allowed^(1u<<s),1u<<s,rs);
    }
    return rs;
}
bool makes(const vector<Rule>& rs,U x){
    for(auto r:rs) if((x&r.req)==r.req && !(x&r.forbid)) return true;
    return false;
}
int refl(int t){
    if(t>=32) return 32+6-(t-32);
    int h=0;
    for(int j=0;j<5;j++) if(t&(1<<j)) h|=1<<(4-j);
    return h;
}
bool canonical(){
    for(int f=0;f<2;f++) for(int b=0;b<2;b++){
        for(int i=0;i<5;i++){
            int t=w[b?4-i:i];
            if(f)t=refl(t);
            if(t<w[i])return false;
            if(t>w[i])break;
        }
    }
    return true;
}
map<int,array<long long,7>> stats;
map<pair<int,int>,array<int,6>> examples;
void check(int n){
    if(!canonical())return;
    int o=0;
    for(int v:p)o+=v<6;
    auto& h=stats[o];h[0]++;
    U full=(1u<<n)-1,R=full&~(a[0]|1u);
    U K=component(p[0],R);
    int m=p[2];
    U safe3=K&~(a[3]|8u);
    assert(!hole(safe3));
    U Nm=a[m]|(1u<<m);
    bool hm0=hole(K&~Nm);
    h[1]+=hm0;
    auto r3=rules(safe3);
    if(r3.empty())return;
    h[2]++;
    // Only the two anticomplete seeds can have a disconnected named residual.
    // The added vertex x is attached to K by its first hole. It joins the
    // other named component iff its neighborhood meets R\K.
    vector<Rule> rm[2]={rules(K&~Nm),rules(R&~Nm)};
    bool hm[2]={hm0,hole(R&~Nm)};
    bool first=false,joint=false,common=false,sep=false;
    auto shared=rules(safe3&~Nm);
    U possible=full&~9u;
    for(U x=possible;x;x=(x-1)&possible){
        if(!makes(r3,x))continue;
        int merged=bool(x&(R^K));
        bool b=hm[merged] || (!(x&(1u<<m)) && makes(rm[merged],x));
        bool c=!(x&(1u<<m)) && makes(shared,x);
        bool s=b && (!merged && R!=K);
        if(first && (!b||joint) && (!c||common) && (!s||sep))continue;
        add(n,x);bool ok=!bad(n+1);del(n);
        if(!ok)continue;
        first=true;
        if(b&&!joint){
            auto key=make_pair(o,int(c));
            if(!examples.count(key))
                examples[key]={w[0],w[1],w[2],w[3],w[4],int(x)};
        }
        joint|=b; common|=c; sep|=s;
        if(common && (R==K || sep))break;
    }
    h[3]+=first;h[4]+=joint;h[5]+=common;h[6]+=sep;
}
void search(int d,int n){
    if(d==5){check(n);return;}
    for(int t=0;t<=36;t++){
        if(t==32||t==33)continue;
        int v=t<32?n:t-32;
        U nb=t<32?(t<<1):a[v];
        if(t<32 && d && p[d-1]>=6)nb|=1u<<p[d-1];
        bool ok=true;
        for(int i=0;i<d;i++)if(p[i]==v||bool(nb&(1u<<p[i]))!=(i==d-1))ok=false;
        if(!ok)continue;
        p[d]=v;w[d]=t;
        if(t>=32){search(d+1,n);continue;}
        add(v,nb);if(!bad(n+1))search(d+1,n+1);del(v);
    }
}
int main(){
    for(int i=0;i<6;i++)a[i]=(1<<((i+1)%6))|(1<<((i+5)%6));
    search(0,6);
    puts("overlap orbits midpointHoleAlready rawFirstPossible firstWithOne jointWithOne commonWithOne jointStillSeparate");
    for(auto [o,h]:stats){
        printf("%d",o);for(auto t:h)printf(" %lld",t);puts("");
    }
    puts("example: overlap commonAtDiscovery word[5] xNeighborhoodMask");
    for(auto [key,e]:examples){
        printf("%d %d",key.first,key.second);for(auto t:e)printf(" %d",t);puts("");
    }
}
"""
with tempfile.TemporaryDirectory() as d:
    exe = os.path.join(d, "one_extension")
    cc = shutil.which("c++") or shutil.which("g++")
    subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=src, text=True, check=True)
    subprocess.run([exe], check=True, timeout=275)
```
