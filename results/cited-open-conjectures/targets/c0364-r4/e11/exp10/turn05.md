```python
from itertools import combinations_with_replacement, permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

def col(p):
    return tuple(int(i<p) for i in range(8))
def dual(x):
    return tuple(x[0]-v for v in reversed(x))
def orbit(b):
    l,m,v=b
    t=(tuple(x-l[-1] for x in l),tuple(x-m[-1] for x in m),dual(v))
    for u in (t,tuple(map(dual,t))):
        for a,d,z in permutations(u):
            w=dual(z)
            s,r=divmod(sum(a)+sum(d)-sum(w),8)
            assert not r and s>=0
            yield a,d,tuple(x+s for x in w)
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
old=set()
for p in range(9):
    for q in range(9):
        for j in range(max(0,p+q-8),min(p,q)+1):
            b=col(p),col(q),tuple(x+y for x,y in zip(col(j),col(p+q-j)))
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
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using u64=uint64_t;
using B=array<u64,3>;
using H=array<unsigned char,64>;
int digit(u64 x,int i){return (x>>(8*i))&255;}
B plusb(B a,B b){for(int i=0;i<3;i++)a[i]+=b[i];return a;}
H plush(H a,const H& b){for(int i=0;i<64;i++)a[i]+=b[i];return a;}
void printb(B b){for(auto x:b){cout<<" (";for(int j=0;j<8;j++)cout<<(j?",":"")<<digit(x,j);cout<<")";}}
void printh(H h){cout<<" [";for(int i=0;i<64;i++)if(h[i])cout<<" "<<i/8+1<<":"<<i%8+1<<":"<<(int)h[i];cout<<" ]";}

// The word is read right-to-left in each row, from the top row down.
struct LR{
    int r[256],above[256],right[256],hi[256],lab[256],used[8]{},m[8];
    H h{}; int n=0,cap,count=0;
    vector<H>* out;
    void rec(int i){
        if(i==n){count++;if(out)out->push_back(h);return;}
        int row=r[i],lo=above[i]<0?0:lab[above[i]]+1;
        int top=right[i]<0?hi[i]:min(hi[i],lab[right[i]]);
        for(int k=lo;k<=top;k++){
            if(used[k]==m[k] || (k && used[k]>=used[k-1]))continue;
            lab[i]=k;used[k]++;if(out)h[8*row+k]++;
            rec(i+1);
            if(out)h[8*row+k]--;used[k]--;
            if(count==cap)return;
        }
    }
    int run(B b,int limit,vector<H>* output=nullptr){
        cap=limit;out=output;
        int l[8],v[8],height=0,first[8];
        for(int i=0;i<8;i++){l[i]=digit(b[0],i);m[i]=digit(b[1],i);v[i]=digit(b[2],i);height+=(m[i]>0);assert(l[i]<=v[i]);}
        for(int i=0;i<8;i++){
            first[i]=n;
            for(int c=v[i]-1;c>=l[i];c--){
                assert(n<256);r[n]=i;
                above[n]=(i && c>=l[i-1] && c<v[i-1])?first[i-1]+v[i-1]-1-c:-1;
                right[n]=(c+1<v[i])?n-1:-1;
                int below=0;for(int j=i+1;j<8;j++)below+=v[j]>c;
                hi[n]=min(i,height-1-below);n++;
            }
        }
        rec(0);return count;
    }
};
struct Gen{B b;vector<H> hs;int p,w;bool old;};
struct Edge{int i,j,next;};
struct Cache{B b{};int c=0;};
static Cache cache1[1<<19];
int basecount(B b){
    u64 t=(b[0]*0x9e3779b185ebca87ULL)^(b[1]*0xa24baed4963ee407ULL)^(b[2]*0x9fb21c651e98df25ULL);
    t^=t>>29;t*=0xbf58476d1ce4e5b9ULL;t^=t>>32;
    Cache &s=cache1[t&((1<<19)-1)];
    if(s.c && s.b==b)return s.c;
    s.b=b;return s.c=LR().run(b,5);
}
vector<Gen> g;
struct Stats{
    long long raw=0,hist[6]{},bad[5]{},sums3=0;
    map<pair<int,int>,long long> types;set<B> distinct;
};
bool shown4=false;
void test(Stats& t,int i,int j,int k,int f){
    const auto &a=g[i],&d=g[j],&e=g[k],&z=g[f];
    if(a.old && d.old && e.old && z.old)return;
    t.raw++;
    int w=a.w+d.w+e.w+z.w;
    int x=w&255,y=(w>>8)&255,v=w>>16;
    if(min({x,y,v})<6 || max({x,y,v})<12)return;
    B S=plusb(plusb(a.b,d.b),plusb(e.b,z.b)),b=S;
    for(auto &u:b){assert(!(u&0x0101010101010101ULL));u>>=1;}
    int c=basecount(b);assert(c>0);t.hist[c]++;
    if(c!=3 && c!=4)return;
    vector<H> base;
    assert(LR().run(b,5,&base)==c);
    set<H> pairs;
    for(int u=0;u<c;u++)for(int s=0;s<=u;s++)pairs.insert(plush(base[u],base[s]));
    bool nonsplit=false;H outside{};
    for(auto &h1:a.hs)for(auto &h2:d.hs)for(auto &h3:e.hs)for(auto &h4:z.hs){
        H h=plush(plush(h1,h2),plush(h3,h4));
        if(c==3)t.sums3++;
        if(!pairs.count(h)){nonsplit=true;outside=h;}
    }
    t.bad[c]+=nonsplit;
    if(c==4 && nonsplit && !shown4){
        cout<<"FIRST BASE-FOUR NONSPLIT";printb(b);cout<<" doubled array";printh(outside);
        cout<<" generator boundaries:";for(int id:{i,j,k,f})printb(g[id].b);cout<<endl;shown4=true;
    }
    if(c==3){
        vector<H> doubled;int h2=LR().run(S,7,&doubled);
        t.types[{(int)pairs.size(),h2}]++;t.distinct.insert(b);
        if(h2<7){
            for(auto &h:pairs)assert(find(doubled.begin(),doubled.end(),h)!=doubled.end());
            if(pairs.size()==6)assert(!nonsplit);
        }else{
            cout<<"COUNTEREXAMPLE:";printb(b);cout<<" THREE BASE ARRAYS";
            for(auto &h:base)printh(h);cout<<" SEVEN DOUBLED ARRAYS";
            for(auto &h:doubled)printh(h);cout<<endl;exit(0);
        }
    }
}
int main(){
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    int n;cin>>n;
    for(int id=0;id<n;id++){
        B b{};int old;cin>>old;int p=0,w=0;
        for(int u=0;u<3;u++){
            for(int j=0;j<8;j++){int x;cin>>x;b[u]|=u64(x)<<(8*j);p|=(x&1)<<(8*u+j);}
            w|=(digit(b[u],0)-digit(b[u],7))<<(8*u);
        }
        vector<H> hs;int c=LR().run(b,7,&hs);assert(c>0 && c<7 && p);
        g.push_back({b,hs,p,w,bool(old)});
    }
    stable_sort(g.begin(),g.end(),[](auto &a,auto &b){return a.hs.size()<b.hs.size();});
    int ones=0;while(ones<n && g[ones].hs.size()==1)ones++;
    assert(ones==1400);
    vector<int> head(1<<24,-1);vector<Edge> edges;edges.reserve(ones*(ones-1)/2);
    for(int i=0;i<ones;i++)for(int j=i+1;j<ones;j++){
        int p=g[i].p^g[j].p;if(!p)continue;
        int h=head[p];head[p]=edges.size();edges.push_back({i,j,h});
    }
    for(int phase=0;phase<2;phase++){
        Stats t;int k=phase?ones:2,end=phase?n:ones;
        for(;k<end;k++){
            if(sec()>250)break;
            for(int f=k+1;f<n;f++){
                int p=g[k].p^g[f].p;if(!p)continue;
                for(int q=head[p];q>=0;q=edges[q].next){
                    auto &s=edges[q];if(s.j>=k || g[s.i].p==g[k].p || g[s.i].p==g[f].p)continue;
                    test(t,s.i,s.j,k,f);
                }
            }
        }
        cout<<"quartets with "<<(phase?"exactly two":"at least three")<<" multiplicity-one boundaries, at least one new: complete "<<(k==end)
            <<" next k "<<k<<" of "<<end<<" circuits "<<t.raw<<" spread-qualified histogram (1,2,3,4,>=5):";
        for(int c=1;c<=5;c++)cout<<" "<<t.hist[c];
        cout<<" base-three (pair count,H2):";for(auto &x:t.types)cout<<" ("<<x.first.first<<","<<x.first.second<<")="<<x.second;
        cout<<" distinct base-three "<<t.distinct.size()<<" generator-hive tuples at base three "<<t.sums3
            <<" nonsplit circuits at base three/four "<<t.bad[3]<<"/"<<t.bad[4]<<" seconds "<<sec()<<endl;
        if(k!=end)break;
    }
}
'''
with TemporaryDirectory(prefix="lr4-") as tmp:
    p=Path(tmp)
    (p/"run.cpp").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3",str(p/"run.cpp"),"-o",str(p/"run")],check=True)
    data=str(len(G))+"\n"+"\n".join(" ".join(map(str,(int(b in old),*b[0],*b[1],*b[2]))) for b in sorted(G))
    subprocess.run([str(p/"run")],input=data,text=True,check=True)
```
