```python
from itertools import permutations, combinations_with_replacement
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

def col(p):
    return tuple(int(i<p) for i in range(8))
def dual(x):
    return tuple(x[0]-v for v in x[::-1])
def orbit(b):
    l,m,v=b
    T=(tuple(i-l[-1] for i in l),tuple(i-m[-1] for i in m),dual(v))
    for Q in (T,tuple(map(dual,T))):
        for x,y,z in permutations(Q):
            a=dual(z)
            s,r=divmod(sum(x)+sum(y)-sum(a),8)
            assert not r and s>=0
            yield x,y,tuple(i+s for i in a)
def minbound(h):
    rows=[h.to_bytes(64,"little")[8*r:8*r+8] for r in range(8)]
    l=[0]*8
    for r in reversed(range(7)):
        up=down=gap=0
        for k in range(8):
            down+=rows[r+1][k]
            gap=max(gap,down-up)
            up+=rows[r][k]
        l[r]=l[r+1]+gap
    return tuple(l),tuple(map(sum,zip(*rows))),tuple(x+sum(y) for x,y in zip(l,rows))
G=set()
for p in range(9):
    for q in range(9):
        for j in range(max(0,p+q-8),min(p,q)+1):
            b=col(p),col(q),tuple(x+y for x,y in zip(col(j),col(p+q-j)))
            G.add(b)
            G.update(orbit(b))
C=[]
for mask in range(1,256):
    h=sum(1<<(8*(8*r+k)) for k,r in enumerate(r for r in range(8) if mask>>r&1))
    b=minbound(h)
    G.update(orbit(b))
    C.append((h,b[0][0]))
G.discard((col(0),)*3)
assert len(G)==716
W={}
for (x,p),(y,q) in combinations_with_replacement(C,2):
    W[x+y]=min(W.get(x+y,99),p+q)
for h,w in W.items():
    b=minbound(h)
    if b[0][0]<w:
        G.update(orbit(b))
assert len(G)==8410

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using u64=uint64_t;
using B=array<u64,3>;
using H=array<unsigned char,64>;
int dig(u64 x,int i){return (x>>(8*i))&255;}
H add(H a,const H& b){for(int i=0;i<64;i++)a[i]+=b[i];return a;}
void pb(B b){for(auto x:b){cout<<" (";for(int j=0;j<8;j++)cout<<(j?",":"")<<dig(x,j);cout<<")";}}
void ph(H h){cout<<" [";for(int i=0;i<64;i++)if(h[i])cout<<" "<<i/8+1<<":"<<i%8+1<<":"<<(int)h[i];cout<<" ]";}

struct LR{
    int row[256],above[256],right[256],hi[256],lab[256],used[8]{},m[8];
    H h{};int n=0,cap,count=0;
    vector<H>* out;
    void rec(int i){
        if(i==n){count++;if(out)out->push_back(h);return;}
        int r=row[i],lo=above[i]<0?0:lab[above[i]]+1;
        int top=right[i]<0?hi[i]:min(hi[i],lab[right[i]]);
        for(int k=lo;k<=top;k++){
            if(used[k]==m[k] || (k && used[k]>=used[k-1]))continue;
            lab[i]=k;used[k]++;if(out)h[8*r+k]++;
            rec(i+1);
            if(out)h[8*r+k]--;used[k]--;
            if(count==cap)return;
        }
    }
    int run(B b,int limit,vector<H>* output=nullptr){
        out=output;cap=limit;
        int l[8],v[8],height=0,first[8];
        for(int i=0;i<8;i++){l[i]=dig(b[0],i);m[i]=dig(b[1],i);v[i]=dig(b[2],i);height+=m[i]>0;assert(l[i]<=v[i]);}
        for(int i=0;i<8;i++){
            first[i]=n;
            for(int c=v[i]-1;c>=l[i];c--){
                assert(n<256);row[n]=i;
                above[n]=(i && c>=l[i-1] && c<v[i-1])?first[i-1]+v[i-1]-1-c:-1;
                right[n]=(c+1<v[i])?n-1:-1;
                int below=0;for(int j=i+1;j<8;j++)below+=v[j]>c;
                hi[n]=min(i,height-1-below);n++;
            }
        }
        rec(0);return count;
    }
};
struct Gen{B b;vector<H> hs;int p,w,sh;};
struct Edge{int ij,next;};
struct Cache{B b{};int c=0;};
static Cache cache1[1<<20];
int basecount(B b){
    u64 t=(b[0]*0x9e3779b185ebca87ULL)^(b[1]*0xa24baed4963ee407ULL)^(b[2]*0x9fb21c651e98df25ULL);
    t^=t>>29;t*=0xbf58476d1ce4e5b9ULL;t^=t>>32;
    Cache &s=cache1[t&((1<<20)-1)];
    if(s.c && s.b==b)return s.c;
    s.b=b;return s.c=LR().run(b,5);
}
vector<Gen> g;
struct Stats{
    long long raw=0,hist[6]{},nonsplit[5]{},hivetuples=0,qualified=0;
    map<pair<int,int>,long long> types;set<B> distinct;
} stats[2];
bool shown4=false;
int ones;
void test(int i,int j,int k,int f){
    const auto &a=g[i],&d=g[j],&e=g[k],&z=g[f];
    Stats& t=stats[i<ones];
    t.raw++;
    int w=a.w+d.w+e.w+z.w,x=w&255,y=(w>>8)&255,v=w>>16;
    if(min({x,y,v})<6 || max({x,y,v})<12)return;
    B S,b;
    for(int u=0;u<3;u++){
        S[u]=a.b[u]+d.b[u]+e.b[u]+z.b[u];
        assert(!(S[u]&0x0101010101010101ULL));b[u]=S[u]>>1;
    }
    int c=basecount(b);assert(c>0);t.hist[c]++;t.qualified++;
    if(c!=3 && c!=4)return;
    vector<H> base;
    assert(LR().run(b,5,&base)==c);
    set<H> pairs;
    for(int u=0;u<c;u++)for(int s=0;s<=u;s++)pairs.insert(add(base[u],base[s]));
    bool nonsplit=false;H outside{};
    for(auto &h1:a.hs)for(auto &h2:d.hs)for(auto &h3:e.hs)for(auto &h4:z.hs){
        H h=add(add(h1,h2),add(h3,h4));if(c==3)t.hivetuples++;
        if(!pairs.count(h)){nonsplit=true;outside=h;}
    }
    t.nonsplit[c]+=nonsplit;
    if(c==4 && nonsplit && !shown4){
        cout<<"FIRST BASE-FOUR NONSPLIT";pb(b);cout<<" doubled array";ph(outside);
        cout<<" generators:";for(int id:{i,j,k,f})pb(g[id].b);cout<<endl;shown4=true;
    }
    if(c!=3)return;
    vector<H> doubled;int h2=LR().run(S,7,&doubled);
    t.types[{(int)pairs.size(),h2}]++;t.distinct.insert(b);
    if(h2<7){
        for(auto &h:pairs)assert(find(doubled.begin(),doubled.end(),h)!=doubled.end());
        if(pairs.size()==6)assert(!nonsplit);
    }else{
        cout<<"COUNTEREXAMPLE:";pb(b);cout<<" THREE BASE ARRAYS";
        for(auto &h:base)ph(h);cout<<" SEVEN DOUBLED ARRAYS";
        for(auto &h:doubled)ph(h);cout<<endl;exit(0);
    }
}
int main(){
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    int n;cin>>n;assert(n<(1<<14));
    int nh=0;
    for(int id=0;id<n;id++){
        B b{};int p=0,w=0;
        for(int u=0;u<3;u++){
            for(int j=0;j<8;j++){int x;cin>>x;b[u]|=u64(x)<<(8*j);p|=(x&1)<<(8*u+j);}
            w|=(dig(b[u],0)-dig(b[u],7))<<(8*u);
        }
        vector<H> hs;int c=LR().run(b,7,&hs);assert(c>0 && c<7 && p);nh+=c;
        int sh=(p^(p>>4)^(p>>8)^(p>>12)^(p>>16)^(p>>20))&15;
        g.push_back({b,hs,p,w,sh});
    }
    stable_sort(g.begin(),g.end(),[](auto &a,auto &b){return a.hs.size()<b.hs.size();});
    while(ones<n && g[ones].hs.size()==1)ones++;
    assert(ones==1400 && nh==19775);
    array<vector<int>,16> groups;
    for(int i=0;i<n;i++)groups[g[i].sh].push_back(i);
    vector<int> head(1<<24,-1);
    // For i<j<k<f, at most one unique-hive boundary iff j>=ones.
    // Insert earlier pairs by their last index. Equal XOR and four
    // different nonzero masks are precisely the length-four circuits.
    bool complete=true;
    for(int shard=0;shard<16;shard++){
        fill(head.begin(),head.end(),-1);
        vector<Edge> edges;edges.reserve(2500000);
        int k=ones+1;
        for(;k+1<n;k++){
            if((k&31)==0 && sec()>253){complete=false;break;}
            int j=k-1;
            for(int i:groups[g[j].sh^shard]){
                if(i>=j)break;
                int p=g[i].p^g[j].p;if(!p)continue;
                int h=head[p];head[p]=edges.size();edges.push_back({(i<<14)|j,h});
            }
            auto &fs=groups[g[k].sh^shard];
            for(auto it=upper_bound(fs.begin(),fs.end(),k);it!=fs.end();it++){
                int f=*it,p=g[k].p^g[f].p;if(!p)continue;
                for(int q=head[p];q>=0;q=edges[q].next){
                    int ij=edges[q].ij,i=ij>>14;
                    if(g[i].p==g[k].p || g[i].p==g[f].p)continue;
                    test(i,ij&16383,k,f);
                }
            }
        }
        cout<<"shard "<<shard<<" complete "<<complete<<" next k "<<k<<" total circuits "
            <<stats[0].raw+stats[1].raw<<" elapsed "<<sec()<<endl;
        if(!complete)break;
    }
    set<B> distinct;
    for(int u:{1,0}){
        auto &t=stats[u];distinct.insert(t.distinct.begin(),t.distinct.end());
        cout<<"exactly "<<u<<" multiplicity-one boundaries, complete "<<complete<<" raw "<<t.raw<<" qualified "
            <<t.qualified<<" histogram (1,2,3,4,>=5):";
        for(int c=1;c<=5;c++)cout<<" "<<t.hist[c];
        cout<<" base-three (pair count,H2):";for(auto &x:t.types)cout<<" ("<<x.first.first<<","<<x.first.second<<")="<<x.second;
        cout<<" distinct base-three "<<t.distinct.size()<<" generator-hive tuples at base three "<<t.hivetuples
            <<" nonsplit circuits at base three/four "<<t.nonsplit[3]<<"/"<<t.nonsplit[4]<<endl;
    }
    cout<<"distinct base-three across these two classes "<<distinct.size()<<endl;
}
'''
with TemporaryDirectory(prefix="lr4-rest-") as tmp:
    p=Path(tmp)
    (p/"run.cpp").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3",str(p/"run.cpp"),"-o",str(p/"run")],check=True)
    data=str(len(G))+"\n"+"\n".join(" ".join(map(str,(*l,*m,*v))) for l,m,v in sorted(G))
    subprocess.run([str(p/"run")],input=data,text=True,check=True)
```
