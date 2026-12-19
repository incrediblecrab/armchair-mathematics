```python
import itertools, subprocess, tempfile
from pathlib import Path
import networkx as nx

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def canon(g):
    def rec(p):
        while True:
            q = []
            for t in p:
                groups = {}
                for i in bits(t):
                    key = tuple((g[i] & s).bit_count() for s in p)
                    groups[key] = groups.get(key, 0) | 1 << i
                q.extend(groups[k] for k in sorted(groups))
            if len(q) == len(p):
                break
            p = q
        if len(p) == len(g):
            o = [s.bit_length()-1 for s in p]
            return tuple(sum(((g[i] >> j) & 1) << h for h,j in enumerate(o)) for i in o)
        _, h = min((t.bit_count(),j) for j,t in enumerate(p) if t & (t-1))
        t = p[h]
        previous, keys = [], []
        for i in bits(t):
            if any(not ((g[i]^g[j]) & ~((1 << i)|(1 << j))) for j in previous):
                continue
            previous.append(i)
            keys.append(rec(p[:h]+[1 << i,t ^ (1 << i)]+p[h+1:]))
        return min(keys)
    return rec([(1 << len(g))-1])

def p6(g):
    def walk(v, avail, k):
        a = avail & g[v]
        return bool(a) if k == 1 else any(walk(j,avail & ~g[v],k-1) for j in bits(a))
    return any(walk(i,((1 << len(g))-1) ^ (1 << i),5) for i in range(len(g)))

Fs = set()
for G in nx.graph_atlas_g():
    if len(G) != 7:
        continue
    a = tuple(sum(1 << j for j in G[i]) for i in range(7))
    if p6(a) or max(x.bit_count() for x in a)>5:
        continue
    for m in range(128):
        k = m.bit_count()
        if k>5 or any(not k <= x.bit_count()+((m>>i)&1) <= 5 for i,x in enumerate(a)):
            continue
        g = tuple(x|(((m>>i)&1)<<7) for i,x in enumerate(a))+(m,)
        if not p6(g):
            Fs.add(canon(g))
assert len(Fs) == 6144

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
using U=unsigned;
int pc(U x){return __builtin_popcount(x);}
int id(U x){return __builtin_ctz(x);}
U B(int i){return 1u<<i;}
#define EACH(i,z) for(U T##i=(z),i;T##i&&((i=id(T##i)),true);T##i&=T##i-1)
struct G{
    int n=8;array<U,16>a{};
    void add(U x){a[n]=x;EACH(i,x)a[i]|=B(n);n++;}
    U comp(U left)const{
        U b=left&-left,s=b;
        while(b){U t=0;EACH(i,b)t|=a[i];b=t&left&~s;s|=b;}return s;
    }
    bool path(int i,U s,int k)const{
        U t=s&a[i];if(k==1)return t;
        EACH(j,t)if(path(j,s&~a[i],k-1))return true;
        return false;
    }
    bool p6()const{
        for(int i=n-1;i>=0;i--)if(path(i,(B(n)-1)^B(i),5))return true;
        return false;
    }
    bool fold()const{
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)
          if(i!=j&&!(a[i]&~(a[j]|B(j))))return true;return false;
    }
};
int two(const G&g){
    U a[2][128]={},s[14][14],t[14][14],q[14][14];
    for(int h=0;h<2;h++)for(U x=1;x<128;x++){
        int i=id(x)+7*h;a[h][x]=a[h][x&(x-1)]|g.a[i]|B(i);
    }
    for(int i=0;i<14;i++)for(int j=0;j<14;j++)
        if(!(s[i][j]=16383&~(B(i)|B(j)|g.a[i]|g.a[j])))return 0;
    for(;;){
        for(int i=0;i<14;i++)for(int j=0;j<14;j++){
            U x=s[i][j];t[i][j]=a[0][x&127]|a[1][x>>7];
        }
        for(int i=0;i<14;i++)for(int j=0;j<14;j++){
            U x=t[i][j];EACH(k,g.a[i])x&=t[k][j];q[i][j]=x;
        }
        bool ch=false;
        for(int i=0;i<14;i++)for(int j=0;j<14;j++){
            U x=s[i][j]&q[i][j];EACH(k,g.a[j])x&=q[i][k];
            if(!x)return 0;ch|=x!=s[i][j];s[i][j]=x;
        }
        if(!ch){int sum=0;for(int i=0;i<14;i++)for(int j=i;j<14;j++)sum+=pc(s[i][j]);return sum;}
    }
}
long long leaves=0,stiff=0,raw=0;int hardF=0;
struct Run{
    G F,base;vector<U> comps,need,m,h;U dil[256]={};
    bool one(const G&g,U R)const{
        U s[14],t[14];
        for(int i=0;i<g.n;i++)if(!(s[i]=R&~(g.a[i]|B(i))))return true;
        for(;;){
            for(int i=0;i<g.n;i++)t[i]=dil[s[i]];bool ch=false;
            for(int i=0;i<g.n;i++){
                U x=s[i]&t[i];EACH(j,g.a[i])x&=t[j];
                if(!x)return true;ch|=(x!=s[i]);s[i]=x;
            }
            if(!ch)return false;
        }
    }
    U keep(const G&g,U prior)const{
        U good=0;EACH(i,prior)if(!one(g,need[i]))good|=B(i);return good;
    }
    void rec(const G&g,int low,U prior){
        if(g.n==14){
            ++leaves;if(g.comp(16383)!=16383||g.fold())return;++stiff;
            int states=two(g);if(!states)return;++raw;
            printf("H %d",states);for(int i=0;i<14;i++)printf(" %u",g.a[i]);puts("");return;
        }
        U avail=0;for(int i=0;i<g.n;i++)if(pc(g.a[i])<5)avail|=B(i);
        vector<int> opts;U cover=0;
        for(int k=low;k<(int)m.size();k++)if(!(m[k]&~avail)&&(h[k]&prior)){opts.push_back(k);cover|=m[k];}
        for(U c:comps){
            bool ok=(c&cover)!=0;EACH(i,c)if(g.a[i]&~255u)ok=true;if(!ok)return;
        }
        for(int i=0;i<8;i++)for(int j=0;j<8;j++)if(i!=j&&!(g.a[i]&~(g.a[j]|B(j)))){
            bool ok=false;for(int k:opts)if((m[k]&B(i))&&!(m[k]&B(j))){ok=true;break;}
            if(!ok)return;
        }
        for(int k:opts){
            U allowed=avail&~511u;
            for(U y=allowed;;y=(y-1)&allowed){
                if(pc(m[k])+pc(y)<5){
                    G z=g;z.add(m[k]|B(8)|y);
                    if(!z.p6()){
                        U next=keep(z,prior&h[k]);if(next)rec(z,k,next);
                    }
                }
                if(!y)break;
            }
        }
    }
    void go(G g){
        F=g;base=g;base.add(0);
        for(U x=1;x<256;x++){U b=x&-x;dil[x]=dil[x^b]|g.a[id(b)]|b;}
        for(U l=255;l;){U c=g.comp(l);comps.push_back(c);l^=c;if(!one(g,c))need.push_back(c);}
        if(need.empty())return;++hardF;
        U eligible=0;for(int i=0;i<8;i++){if(!g.a[i])return;if(pc(g.a[i])<5)eligible|=B(i);}
        for(U x=1;x<256;x++)if(!(x&~eligible)&&pc(x)<5){
            G t=base;t.add(x|B(8));if(t.p6())continue;
            U s=keep(t,B(need.size())-1);if(s){m.push_back(x);h.push_back(s);}
        }
        rec(base,0,B(need.size())-1);
    }
};
int main(){
    for(G g;scanf("%u",&g.a[0])==1;){for(int i=1;i<8;i++)if(scanf("%u",&g.a[i])!=1)return 1;Run{}.go(g);}
    printf("hardF=%d leaves=%lld stiff=%lld raw=%lld\n",hardF,leaves,stiff,raw);
}
'''
with tempfile.TemporaryDirectory(prefix="degree5-",dir=".") as tmp:
    w = Path(tmp).resolve()
    (w/"s.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","s.cpp","-o","go"],cwd=w,check=True)
    data = "".join(" ".join(map(str,g))+"\n" for g in sorted(Fs))
    out = subprocess.run([str(w/"go")],input=data,text=True,cwd=w,capture_output=True,check=True,timeout=235).stdout
print(out, end="")
distinct = {}
for line in out.splitlines():
    if not line.startswith("H "):
        continue
    _,st,*rs = line.split()
    g = canon(tuple(map(int,rs)))
    if g in distinct:
        continue
    distinct[g] = int(st)
    G = nx.empty_graph(14)
    G.add_edges_from((i,j) for i in G for j in bits(g[i]) if j<i)
    tag = nx.to_graph6_bytes(G,header=False).strip().decode()
    D = [set((i,*G[i])) for i in G]
    triples = [c for c in itertools.combinations(G,3) if len(set.union(*(D[i] for i in c)))==14]
    # v-x-i-j-k-l witnesses use both new vertices; enumerate their ordered H tail i,j,k,l.
    tails = [(1<<i,(1<<j)|(1<<k)|(1<<l)) for i in G for j in G[i]
             for k in G[j] if k!=i and k not in G[i]
             for l in G[k] if l!=j and l!=i and l not in G[i] and l not in G[j]]
    hist = {}
    open_masks = []
    for m in range(1,1<<14):
        if m.bit_count()>5:
            continue
        count = sum(bool(m&a) and not(m&b) for a,b in tails)
        hist[count] = 1+hist.get(count,0)
        if count==0:
            open_masks.append(m)
    remaining = [m for m in open_masks if not p6(tuple(x|(((m>>i)&1)<<15) for i,x in enumerate(g))+(1<<15,m|(1<<14)))]
    print("graph6",repr(tag),"two-cop states",st,"dominating triples",len(triples),
          "private-P4 misses",len(open_masks),"full P6-free attachments",len(remaining))
assert len(distinct)==2
```
