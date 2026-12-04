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
def pieri(p,q,j):
    return col(p),col(q),tuple(x+y for x,y in zip(col(j),col(p+q-j)))
old=set()
for p in range(9):
    for q in range(9):
        for j in range(max(0,p+q-8),min(p,q)+1):
            b=pieri(p,q,j)
            old.add(b)
            old.update(orbit(b))
C=[]
for mask in range(1,256):
    h=sum(1<<(8*(8*r+k)) for k,r in enumerate(r for r in range(8) if mask>>r&1))
    b=minbound(h)
    old.update(orbit(b))
    C.append((h,b[0][0]))
old.discard((col(0),)*3)
assert len(old)==716
W={}
for (x,p),(y,q) in combinations_with_replacement(C,2):
    W[x+y]=min(W.get(x+y,99),p+q)
G=set(old)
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
using H=array<u64,8>;
int dig(u64 x,int i){return (x>>(8*i))&255;}
template<size_t N> array<u64,N> add(array<u64,N> a,const array<u64,N>& b){
    for(int i=0;i<int(N);i++)a[i]+=b[i];return a;
}
void pb(B b){for(auto x:b){cout<<" (";for(int j=0;j<8;j++)cout<<(j?",":"")<<dig(x,j);cout<<")";}}
void ph(H h){cout<<" [";for(int i=0;i<8;i++)for(int k=0;k<8;k++)if(dig(h[i],k))
    cout<<" "<<i+1<<":"<<k+1<<":"<<dig(h[i],k);cout<<" ]";}
B half(B b){for(auto &u:b){assert(!(u&0x0101010101010101ULL));u>>=1;}return b;}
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
            lab[i]=k;used[k]++;if(out)h[r]+=u64(1)<<(8*k);
            rec(i+1);
            if(out)h[r]-=u64(1)<<(8*k);used[k]--;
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
struct Gen{B b;H h;int p,w;};
vector<Gen> g;
struct Edge{int ij,next;};
struct Cache{B b{};int c=0;};
static Cache cache1[1<<20];
u64 hashb(B b){
    u64 t=(b[0]*0x9e3779b185ebca87ULL)^(b[1]*0xa24baed4963ee407ULL)^(b[2]*0x9fb21c651e98df25ULL);
    t^=t>>29;t*=0xbf58476d1ce4e5b9ULL;return t^(t>>32);
}
int basecount(B b,u64 key){
    Cache &s=cache1[key&((1<<20)-1)];
    if(s.c && s.b==b)return s.c;
    s.b=b;return s.c=LR().run(b,5);
}
struct PairCache{B b{};array<H,10> pairs;int n=0,h2=0;};
static PairCache cache2[1<<15];
PairCache& ps(B b,B S,int c,u64 key){
    auto &s=cache2[(key>>20)&32767];
    if(s.n && b==s.b)return s;
    vector<H> base;assert(LR().run(b,5,&base)==c);
    s.b=b;s.n=0;s.h2=0;
    for(int i=0;i<c;i++)for(int j=0;j<=i;j++)s.pairs[s.n++]=add(base[i],base[j]);
    sort(s.pairs.begin(),s.pairs.begin()+s.n);
    s.n=unique(s.pairs.begin(),s.pairs.begin()+s.n)-s.pairs.begin();
    if(c==3){
        vector<H> D;s.h2=LR().run(S,7,&D);
        if(s.h2==7){
            cout<<"COUNTEREXAMPLE:";pb(b);cout<<" 3 BASE:";for(auto h:base)ph(h);
            cout<<" 7 DOUBLED:";for(auto h:D)ph(h);cout<<endl;exit(0);
        }
        for(int i=0;i<s.n;i++)assert(find(D.begin(),D.end(),s.pairs[i])!=D.end());
    }
    return s;
}
struct Stats{
    long long raw=0,qualified=0,hist[6]{},bad[5]{};
    set<B> distinct;map<pair<int,int>,long long> types;
};
B readb(){B b{};for(auto &u:b)for(int j=0;j<8;j++){int x;cin>>x;u|=u64(x)<<(8*j);}return b;}
int main(){
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    int n;cin>>n;
    for(int i=0;i<n;i++){
        B b=readb();int p=0,w=0;
        for(int u=0;u<3;u++){
            for(int j=0;j<8;j++)p|=(dig(b[u],j)&1)<<(8*u+j);
            w|=(dig(b[u],0)-dig(b[u],7))<<(8*u);
        }
        vector<H> Hs;if(LR().run(b,2,&Hs)==1){assert(p);g.push_back({b,Hs[0],p,w});}
        if(i==715)assert(g.size()==716);
    }
    assert(g.size()==1400);
    // Positive control from the six-Pieri-generator search.
    B S{};H control{};
    for(int i=0;i<6;i++){
        B b=readb();vector<H> hs;assert(LR().run(b,2,&hs)==1);
        control=add(control,hs[0]);S=add(S,b);
    }
    vector<H> base,D;
    assert(LR().run(half(S),1000,&base)==5);
    assert(LR().run(S,1000,&D)<1000);
    set<H> pairs;for(auto x:base)for(auto y:base)pairs.insert(add(x,y));
    assert(!pairs.count(control) && find(D.begin(),D.end(),control)!=D.end());
    cout<<"positive control base";pb(half(S));cout<<" H(1),H(2),pair sums "<<base.size()<<","<<D.size()<<","<<pairs.size()
        <<" nonsplit doubled row:label:count";ph(control);cout<<endl;

    bool shown4=false;
    for(int phase=0;phase<2;phase++){
        int n=phase?1400:716,lower=phase?716:0;
        Stats t;
        vector<int> head(1<<24,-1);
        vector<Edge> edges;edges.reserve(n*(n-1)/2);
        int k=2;
        for(;k+2<n;k++){
            if(sec()>248)break;
            int j=k-1;
            for(int i=0;i<j;i++){
                int sig=g[i].p^g[j].p;if(!sig)continue;
                int prev=head[sig];head[sig]=edges.size();edges.push_back({(i<<12)|j,prev});
            }
            for(int l=k+1;l+1<n;l++){
                int kl=g[k].p^g[l].p;if(!kl)continue;
                const B klb=add(g[k].b,g[l].b);
                for(int f=max(lower,l+1);f<n;f++){
                    int fp=g[f].p;
                    if(fp==g[k].p || fp==g[l].p)continue;
                    int q=head[kl^fp];if(q<0)continue;
                    const B tail=add(klb,g[f].b);
                    int wt=g[k].w+g[l].w+g[f].w;
                    for(;q>=0;q=edges[q].next){
                        int ij=edges[q].ij,i=ij>>12,j=ij&4095;
                        int pi=g[i].p,pj=g[j].p;
                        // For five nonzero masks summing to zero, a proper
                        // dependence exists iff a pair has equal signatures.
                        if(pi==g[k].p || pi==g[l].p || pi==fp || pj==g[k].p || pj==g[l].p || pj==fp)continue;
                        t.raw++;
                        int w=wt+g[i].w+g[j].w,x=w&255,y=(w>>8)&255,v=w>>16;
                        bool qual=min({x,y,v})>=6 && max({x,y,v})>=12;
                        t.qualified+=qual;
                        if(phase && !qual)continue;
                        B S=add(add(tail,g[i].b),g[j].b),b=half(S);
                        u64 key=hashb(b);
                        int c=basecount(b,key);assert(c>0);t.hist[c]++;
                        if(c!=3 && c!=4)continue;
                        auto &s=ps(b,S,c,key);
                        H Z=add(add(add(g[k].h,g[l].h),g[f].h),add(g[i].h,g[j].h));
                        bool split=binary_search(s.pairs.begin(),s.pairs.begin()+s.n,Z);
                        t.bad[c]+=!split;
                        if(c==3){
                            t.distinct.insert(b);t.types[{s.n,s.h2}]++;
                            if(s.n==s.h2)assert(split);
                        }else if(!split && !shown4){
                            shown4=true;cout<<"BASE-FOUR NONSPLIT:";pb(b);cout<<" generating boundaries:";
                            for(int id:{i,j,k,l,f})pb(g[id].b);cout<<" Z:";ph(Z);cout<<endl;
                        }
                    }
                }
            }
        }
        cout<<"length 5 phase "<<phase<<" complete "<<(k+2>=n)<<" next middle index "<<k
            <<" of "<<n-2<<" raw "<<t.raw<<" spread-qualified "<<t.qualified
            <<" tested histogram (1,2,3,4,>=5):";for(int c=1;c<=5;c++)cout<<" "<<t.hist[c];
        cout<<" base-three (pair count,H2):";for(auto &p:t.types)cout<<" ("<<p.first.first<<","<<p.first.second<<")="<<p.second;
        cout<<" distinct base-three "<<t.distinct.size()<<" nonsplit at 3/4 "<<t.bad[3]<<"/"<<t.bad[4]
            <<" seconds "<<sec()<<endl;
        if(k+2<n)break;
    }
}
'''
with TemporaryDirectory(prefix="lr5-") as tmp:
    p=Path(tmp)
    (p/"run.cpp").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3",str(p/"run.cpp"),"-o",str(p/"run")],check=True)
    order=sorted(old)+sorted(G-old)
    control=[pieri(*t) for t in ((1,1,0),(1,3,1),(2,1,1),(2,3,0),(4,4,3),(4,4,4))]
    data=str(len(order))+"\n"+"\n".join(" ".join(map(str,(*l,*m,*v))) for l,m,v in order+control)
    subprocess.run([str(p/"run")],input=data,text=True,check=True)
```
