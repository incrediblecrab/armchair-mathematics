```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import factorial, prod
from pathlib import Path
import base64, hashlib, json, shutil, subprocess, tempfile, time, zlib
import networkx as nx

# Rebuild the inputs in this invocation; no files from an earlier run are needed.
w = Path(tempfile.mkdtemp(prefix="individual312-", dir=".")).resolve()
profiles = [(0,p,12-p,l,h) for p in (4,5,6) for l in range(3,p)
            for h in range(12-p+l,12)] + [(1,5,6,2,12)]
expected = {
    (0,4,8,11):(105,8388608), (0,5,7,10):(357,52521875),
    (0,5,7,11):(242,37515625), (0,6,6,9):(384,50388480),
    (0,6,6,10):(468,77262336), (0,6,6,11):(316,60466176),
    (1,5,6,12):(12514,560105280)
}
def code(g, centers, colors):
    def rec(u,parent):
        return colors[u], tuple(sorted(rec(v,u) for v in g[u] if v!=parent))
    return min(rec(c,None) for c in centers)
@cache
def aut(t):
    return prod(aut(k)**m * factorial(m) for k,m in Counter(t[1]).items())
cat = defaultdict(set)
marked = set()
for n in range(1,14):
    for g in ([nx.empty_graph(1)] if n==1 else nx.nonisomorphic_trees(n)):
        cen = nx.center(g)
        bip = nx.algorithms.bipartite.color(g)
        for flip in range(2):
            c = {v:bip[v]^flip for v in g}
            a = sum(i==0 for i in c.values())
            b = n-a
            if n<=12 and a<=6 and b<=8:
                cat[a,b].add(code(g,cen,c))
            if (a,b)==(6,7):
                for i,j in product([v for v in g if not c[v]],[v for v in g if c[v]]):
                    if j not in g[i]:
                        c[i],c[j] = 2,3
                        marked.add(code(g,cen,c))
                        c[i],c[j] = 0,1
@cache
def forests(a,b,k):
    if k==0:
        return ((),) if (a,b)==(0,0) else ()
    if a+b<k:
        return ()
    out = set()
    for (i,j),types in cat.items():
        if i<=a and j<=b and a+b-i-j>=k-1:
            for rem in forests(a-i,b-j,k-1):
                out.update((t,)+rem for t in types if not rem or t<=rem[0])
    return tuple(sorted(out))
def emit(f,r,p,q):
    ids = [iter(range(p)),iter(range(p,p+q)),iter([11]),iter([11])]
    row = [0]*12
    def rec(t):
        c,children = t
        u = next(ids[c])
        for child in children:
            v = rec(child)
            i,j = (u,v) if c%2 else (v,u)
            assert i!=j and not (row[i]>>j&1)
            row[i] |= 1<<j
        return u
    for t in f:
        rec(t)
    st = prod(aut(t)**m * factorial(m) for t,m in Counter(f).items())
    wt,rem = divmod(factorial(p)*factorial(q),st)
    assert rem==0
    return tuple(row[p:]),wt
data = {}
for (r,p,q,h),tot in expected.items():
    fs = ((t,) for t in sorted(marked)) if r else forests(p,q,12-h)
    arr = [emit(f,r,p,q) for f in fs]
    assert (len(arr),sum(v for _,v in arr))==tot
    assert len({row for row,_ in arr})==len(arr)
    data[r,p,q,h] = arr
print("Coverage reproduced:",sum(len(data[r,p,q,h]) for r,p,q,l,h in profiles),
      "profile/orbit instances",flush=True)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
constexpr int F=4095,N=34;
int ct(int x){return __builtin_popcount((unsigned)x);}
int ix(int x){return __builtin_ctz((unsigned)x);}
struct Flow{
    int head[N],lev[N],it[N],bal[N]{},to[512],cap[512],nx[512],ne=0;
    Flow(){fill(head,head+N,-1);}
    void add(int u,int v,int c){
        assert(c>=0 && ne+2<=512);
        to[ne]=v;cap[ne]=c;nx[ne]=head[u];head[u]=ne++;
        to[ne]=u;cap[ne]=0;nx[ne]=head[v];head[v]=ne++;
    }
    void bound(int u,int v,int lo,int hi){
        assert(lo<=hi);bal[u]-=lo;bal[v]+=lo;if(hi>lo)add(u,v,hi-lo);
    }
    bool bfs(){
        fill(lev,lev+N,-1);int q[N]={32},n=1;lev[32]=0;
        for(int i=0;i<n;i++)for(int e=head[q[i]];e>=0;e=nx[e])
            if(cap[e] && lev[to[e]]<0){lev[to[e]]=1+lev[q[i]];q[n++]=to[e];}
        return lev[33]>=0;
    }
    int push(int u,int f){
        if(u==33)return f;
        for(int &e=it[u];e>=0;e=nx[e])if(cap[e] && lev[to[e]]==lev[u]+1){
            int d=push(to[e],min(f,cap[e]));
            if(d){cap[e]-=d;cap[e^1]+=d;return d;}
        }
        return 0;
    }
    bool ok(){
        int want=0;
        for(int i=0;i<32;i++)if(bal[i]>0){add(32,i,bal[i]);want+=bal[i];}
        else if(bal[i]<0)add(i,33,-bal[i]);
        while(want && bfs()){
            copy(head,head+N,it);
            while(want){int d=push(32,want);if(!d)break;want-=d;}
        }
        return want==0;
    }
};
using Key=array<unsigned char,12>;
struct Hash{
    size_t operator()(const Key &k)const{
        uint64_t v=14695981039346656037ull;
        for(auto c:k){v^=c;v*=1099511628211ull;}return v;
    }
};
unordered_map<Key,bool,Hash> memo;
int r,p,q,l,P,Q,R,ho[12],hi_[12],freeout[12],A[12],B[12],px[4096],qy[4096];
int uni[4096],dup_[4096],ma[4096],mb[4096];
vector<int> ys[4096];
long long queries=0,flows=0,audits=0;
bool exact(int u,int v,int x,int y,bool cache=true){
    ++queries;
    int S=F^x^y,ex=x^(1<<u),ey=y^(1<<v);
    int in[12]{},out[12]{},j=0;Key key{};
    for(int z=S;z;z&=z-1,++j){
        int i=ix(z);
        if(!(hi_[i]&ex))in[i]=28+j;
        if(!(ho[i]&ey))out[i]=30+j;
    }
    if(cache){
        // The flow instance sees only vertex class, residual degree, cut role
        // (including endpoints), and which of the two separator gates it needs.
        for(int i=0;i<12;i++){
            int b=1<<i, role=x&b?(i==u?1:0):y&b?(i==v?3:2):
                4+int(bool(in[i]))+2*int(bool(out[i]));
            key[i]=8*(A[i]+5*B[i])+role;
        }
        sort(key.begin(),key.begin()+p);
        sort(key.begin()+p,key.begin()+p+q);
        auto it=memo.find(key);if(it!=memo.end())return it->second;
    }
    ++flows;Flow f;
    for(int z=S;z;z&=z-1){
        int i=ix(z);
        if(in[i])f.bound(in[i],16+i,1,11);
        if(out[i])f.bound(4+i,out[i],1,11);
    }
    f.bound(1,0,3*p+3*q-l,3*p+3*q-l);
    f.bound(0,2,3*q-l,3*q-l);f.bound(3,1,3*p-l,3*p-l);
    for(int a=0;a<12;a++){
        int bit=1<<a;
        if(P&bit)f.bound(0,4+a,3,3);else f.bound(2,4+a,B[a],q);
        if(Q&bit)f.bound(16+a,1,3,3);else f.bound(16+a,3,A[a],p);
        int allowed=freeout[a]&((x&bit)?F^y:F);
        for(int z=allowed;z;z&=z-1){
            int b=ix(z);
            f.add(out[a] && ((1<<b)&ey)?out[a]:4+a,
                  in[b] && (bit&ex)?in[b]:16+b,1);
        }
    }
    bool res=f.ok();
    if(cache){
        if(memo.size()>650000)memo.clear();
        memo.emplace(key,res);
    }
    return res;
}
// Independently scan every partition with u in X and v in Y for a sampled
// negative. Bypass the subset recurrences, the cheap filters and the flow cache.
bool raw_exists(int u,int v){
    int other=F^(1<<u)^(1<<v);
    for(int i=other;i;i&=i-1)for(int j=i&(i-1);j;j&=j-1){
        int s=(i&-i)|(j&-j),rem=other^s;
        for(int t=rem;;t=(t-1)&rem){
            int x=t|(1<<u),y=F^x^s;
            if(t && t!=rem){
                bool ok=true;
                for(int z=x;z;z&=z-1){
                    int a=ix(z);
                    if((ho[a]&y)!=(a==u?1<<v:0)){ok=false;break;}
                }
                if(ok && exact(u,v,x,y,false))return true;
            }
            if(t==0)break;
        }
    }
    return false;
}
int main(int argc,char**argv){
    r=atoi(argv[1]);p=atoi(argv[2]);q=atoi(argv[3]);l=atoi(argv[4]);
    P=(1<<p)-1;Q=((1<<q)-1)<<p;R=F^P^Q;assert(ct(R)==r);
    for(int x=0;x<=F;x++){
        px[x]=ct(x&P);qy[x]=ct(x&Q);
        if(ct(x)<2 || ct(x)>8)continue;
        int rest=F^x;
        for(int a=rest;a;a&=a-1)for(int b=a&(a-1);b;b&=b-1)
            ys[x].push_back(rest^(a&-a)^(b&-b));
    }
    int idx=0;
    while(scanf("%d",&ho[p])==1){
        for(int a=p+1;a<12;a++){int n=scanf("%d",&ho[a]);assert(n==1);}
        vector<pair<int,int>> edges;int eno[12][12],maxin[12]{},maxout[12]{};
        fill(hi_,hi_+12,0);
        for(int a=0;a<12;a++){
            freeout[a]=((P&(1<<a))?F:Q)&~(1<<a);maxout[a]=freeout[a]|ho[a];
            for(int z=ho[a];z;z&=z-1){
                int b=ix(z);hi_[b]|=1<<a;eno[a][b]=edges.size();edges.emplace_back(a,b);
            }
            for(int z=maxout[a];z;z&=z-1)maxin[ix(z)]|=1<<a;
        }
        int sa=3*p-l,sb=3*q-l;
        for(int i=0;i<12;i++){
            int b=1<<i;
            B[i]=(b&P)?0:max(0,4-ct(ho[i]));
            A[i]=(b&Q)?0:max(0,4-ct(hi_[i]));
            sa-=A[i];sb-=B[i];
        }
        vector<vector<int>> dom(edges.size());
        if(sa>=0 && sb>=0){
            for(int z=1;z<=F;z++){
                int i=ix(z),a=z&(z-1),b=z&-z;
                uni[z]=uni[a]|ho[i];dup_[z]=dup_[a]|(uni[a]&ho[i]);
                mb[z]=max(mb[a],B[i]+int(bool(Q&b)));
                ma[z]=max(ma[a],A[i]+int(bool(P&b)));
            }
            for(int x=1;x<F;x++){
                int dest=uni[x]&~x;if(!dest || ct(dest)>3)continue;
                for(int y:ys[x]){
                    int bh=dest&y;
                    if(!bh || (bh&(bh-1)) || (dup_[x]&bh))continue;
                    if(mb[x]>q-qy[y] || ma[y]>p-px[x])continue;
                    int lx=px[x]*max(0,4-p-r+ct(y&(P|R)));
                    int ly=qy[y]*max(0,4-q-r+ct(x&(Q|R)));
                    if(lx+ly>l)continue;
                    int v=ix(bh),ut=hi_[v]&x,u=ix(ut);
                    int s=F^x^y;bool ok=true;
                    for(int z=s;z;z&=z-1){
                        int i=ix(z);
                        if(!(maxin[i]&(x^ut)) || !(maxout[i]&(y^bh))){ok=false;break;}
                    }
                    if(!ok)continue;
                    int ax=sa,by=sb;
                    for(int z=(P|R)&~y;z;z&=z-1)
                        ax+=min(A[ix(z)],px[x]-int(bool((z&-z)&x&P)));
                    for(int z=(Q|R)&~x;z;z&=z-1)
                        by+=min(B[ix(z)],qy[y]-int(bool((z&-z)&y&Q)));
                    if(max(lx,3*px[x]-ax)+max(ly,3*qy[y]-by)>l)continue;
                    dom[eno[u][v]].push_back((x<<12)|y);
                }
            }
        }
        vector<int> order(edges.size());iota(order.begin(),order.end(),0);
        stable_sort(order.begin(),order.end(),[&](int a,int b){return dom[a].size()<dom[b].size();});
        int bad=255;
        for(int e:order){
            auto [u,v]=edges[e];bool ok=false;
            for(int xy:dom[e]){
                if(exact(u,v,xy>>12,xy&F)){
                    if(idx%251==0)assert(exact(u,v,xy>>12,xy&F,false));
                    ok=true;break;
                }
            }
            if(!ok){bad=e;break;}
        }
        if(bad!=255 && idx%251==0){
            auto [u,v]=edges[bad];assert(!raw_exists(u,v));++audits;
        }
        putchar(bad);++idx;
    }
    fprintf(stderr,"queries=%lld flows=%lld uncached_negative_audits=%lld",queries,flows,audits);
}
'''
(w/"domain.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++")
assert cc
subprocess.run([cc,"-std=c++17","-O3","-o",str(w/"domain"),str(w/"domain.cpp")],check=True)
allcert = bytearray()
totals = Counter()
for r,p,q,l,h in profiles:
    arr = data[r,p,q,h]
    inp = "".join(" ".join(map(str,row))+"\n" for row,_ in arr).encode()
    start = time.monotonic()
    run = subprocess.run([str(w/"domain"),*map(str,(r,p,q,l))],input=inp,capture_output=True,check=True)
    cert = run.stdout
    assert len(cert)==len(arr) and all(c==255 or c<h for c in cert)
    keep = [i for i,c in enumerate(cert) if c==255]
    weight = sum(arr[i][1] for i in keep)
    totals["survivors"] += len(keep)
    totals["labeled_survivors"] += weight
    allcert.extend(cert)
    print((r,p,q,l,h),"empty",len(arr)-len(keep),"survive",len(keep),
          "labeled_survive",weight,run.stderr.decode(),"sec",round(time.monotonic()-start,2),flush=True)
    # A portable index of survivors for the joint SAT stage, independent of file lifetime.
    bits = sum(1<<i for i in keep).to_bytes((len(arr)+7)//8,"little")
    print("survivor-bits",base64.b85encode(zlib.compress(bits,9)).decode(),flush=True)
print("totals",dict(totals))
# One byte per profile/orbit in the displayed order: 255=survivor, otherwise
# the zero-based rank of a heavy arc in lexicographic (tail,head) order.
print("individual-cert-sha256",hashlib.sha256(allcert).hexdigest())
print("individual-cert-zlib-b85",base64.b85encode(zlib.compress(allcert,9)).decode())
```
