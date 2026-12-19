```python
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

# For two independent red type sets U,V, retain their union. In blue,
# U\V, U∩V, V\U form a three-letter graph with only 0--2 possibly
# missing. Every avoiding order must project to an avoiding word of the
# prescribed three multiplicities. Intersect these exact word languages.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
using A3=array<int,3>;
using A8=array<int,8>;
Clock::time_point endall,deadline;
struct Hash3 {
    size_t operator()(const A3& x)const{
        return ((size_t(x[0])*1000003+x[1])*1000033+x[2]);
    }
};
struct HashVec {
    size_t operator()(const vector<int>& x)const{
        size_t h=1;
        for(int v:x)h=(h^(unsigned)v)*1099511628211ULL;
        return h;
    }
};
vector<A3> nodes(2,A3{0,0,0});
unordered_map<A3,int,Hash3> intern;
map<A3,int> roots;
unsigned char tw[25],pw[25];
int fullL[26][25],projL[26][25];
long long generated=0;
bool expired=false;

// On appending x, old[i]=L(i,j-1). The running h is H(i+1,j).
// Return false as soon as the new prefix has a low-start ten-edge path.
bool append(int j,int x,unsigned char *w,int D[][25],const int* rows){
    int h=0;
    w[j]=x;D[j+1][j]=0;
    for(int i=j-1;i>=0;i--){
        int l=D[j][i],s=l;
        if(!((rows[x]>>w[i])&1)){
            s=max(l,h+1);h=max(h,l+1);
            if(s>=10)return false;
        }
        D[j+1][i]=s;
    }
    return true;
}
int lang(int k,A3& rem){
    if(((++generated)&262143)==0 && Clock::now()>endall)expired=true;
    if(expired)return 0;
    if(rem[0]+rem[1]+rem[2]==0)return 1;
    static const int r[3]={4,0,1};
    A3 nxt={};
    for(int x=0;x<3;x++)if(rem[x] && append(k,x,tw,projL,r)){
        rem[x]--;
        nxt[x]=lang(k+1,rem);
        rem[x]++;
    }
    if(nxt==A3{})return 0;
    auto [it,new_]=intern.emplace(nxt,(int)nodes.size());
    if(new_)nodes.push_back(nxt);
    return it->second;
}
int root(A3 w){
    if(roots.count(w))return roots[w];
    A3 rem=w;
    return roots[w]=lang(0,rem);
}
struct Proj{A8 x;int start;};
vector<Proj> filters;
vector<pair<int,int>> update_[8];
vector<int> st[26];
unordered_set<vector<int>,HashVec> dead;
int r[8],left_[8],ww[8];
long long visits,rejects,leaves;
bool timed,got,only;
unsigned char answer[25];

void dfs(int k){
    visits++;
    if((visits&8191)==0 && Clock::now()>deadline)timed=true;
    if(timed||got)return;
    if(k==25){leaves++;copy(pw,pw+25,answer);got=true;return;}
    vector<int> key;
    if(only){
        key=st[k];
        int counts=0;for(int x=0;x<8;x++)counts=6*counts+left_[x];
        key.push_back(counts);
        if(dead.count(key))return;
    }
    for(int x=0;x<8;x++)if(left_[x]){
        bool ok=true;
        for(auto [f,c]:update_[x])if(nodes[st[k][f]][c]==0){ok=false;break;}
        if(!ok){rejects++;continue;}
        if(!only && !append(k,x,pw,fullL,r))continue;
        pw[k]=x;left_[x]--;
        st[k+1]=st[k];
        for(auto [f,c]:update_[x])st[k+1][f]=nodes[st[k][f]][c];
        dfs(k+1);
        left_[x]++;
        if(timed||got)return;
    }
    if(only && dead.size()<120000)dead.insert(move(key));
}
void setup(){
    filters.clear();for(auto& u:update_)u.clear();
    vector<int> cl;
    int wt[256]={};
    for(int m=1;m<256;m++){
        int ns=0;bool ok=true;
        for(int i=0;i<8;i++)if(m>>i&1){
            wt[m]+=ww[i];ns|=r[i];
        }
        if(!(ns&m) && (ns|m)==255)cl.push_back(m);
    }
    set<A8> seen;
    for(int U:cl)for(int V:cl)if(U<V && (U&V) && wt[U|V]>=11){
        int a=U&~V,b=U&V,c=V&~U;
        if(wt[a]>wt[c])swap(a,c);
        A3 cnt={wt[a],wt[b],wt[c]};
        A8 p;for(int x=0;x<8;x++)
            p[x]=(a>>x&1)?0:(b>>x&1)?1:(c>>x&1)?2:-1;
        if(seen.insert(p).second)filters.push_back({p,root(cnt)});
        if(expired)return;
    }
    sort(filters.begin(),filters.end(),[](auto& a,auto& b){
        return a.start<b.start;
    });
    st[0].clear();
    for(int f=0;f<(int)filters.size();f++){
        st[0].push_back(filters[f].start);
        for(int x=0;x<8;x++)if(filters[f].x[x]>=0)
            update_[x].push_back({f,filters[f].x[x]});
    }
}
int main(){
    endall=Clock::now()+chrono::seconds(250);
    const int wg[][8]={
        {5,4,1,5,4,1,1,4},{5,4,1,4,4,2,1,4},{5,4,1,3,4,3,1,4},
        {5,4,1,2,4,4,1,4},{5,4,1,1,4,5,1,4},{5,4,1,3,5,2,1,4},
        {5,4,1,2,5,3,1,4},{5,4,1,1,5,4,1,4},{4,4,2,4,4,2,1,4},
        {4,4,2,3,5,2,1,4},{5,2,3,4,5,1,1,4},{5,2,3,3,5,2,1,4}};
    const int qr[][8]={{0x38,0xa8,0x58,0x07,0x85,0x43,0xa4,0x52},
                       {0x38,0xc8,0xa8,0x07,0xc1,0x45,0x32,0x16}};
    int excluded=0;
    for(int f=0;f<12;f++){
        copy(qr[f>=10],qr[f>=10]+8,r);copy(wg[f],wg[f]+8,ww);
        setup();if(expired)break;
        printf("family %d: %zu pair-of-clique constraints, %zu shared DFA nodes\n",
               f+1,filters.size(),nodes.size());fflush(stdout);
        for(int mode=0;mode<2;mode++){
            only=(mode==0);timed=got=false;visits=rejects=leaves=0;
            copy(ww,ww+8,left_);dead.clear();
            deadline=min(endall,Clock::now()+chrono::seconds(only?5:13));
            dfs(0);
            printf("  %s visits %lld projection rejects %lld timeout %d word ",
                   only?"projections":"exact",visits,rejects,int(timed));
            if(got)for(int i=0;i<25;i++)printf("%d",answer[i]);
            else printf("-");
            printf("\n");fflush(stdout);
            if(!timed && !got){excluded++;break;}
            if(!only && got){
                printf("WITNESS %d ",f+1);
                for(int i=0;i<25;i++)printf("%d",answer[i]);
                printf("\n");
                return 0;
            }
            if(Clock::now()>=endall)break;
        }
        if(Clock::now()>=endall)break;
    }
    printf("families exhaustively excluded %d of 12; ternary prefixes generated %lld\n",
           excluded,generated);
}
'''
with TemporaryDirectory() as d:
    p = Path(d)
    f, exe = p / "order.cpp", p / "order"
    f.write_text(src)
    subprocess.run([shutil.which("g++") or shutil.which("clang++"), "-O3",
                    "-std=c++17", str(f), "-o", str(exe)], check=True)
    out = subprocess.check_output([str(exe)], text=True, timeout=272)
print(out, flush=True)
for line in out.splitlines():
    if not line.startswith("WITNESS "):
        continue
    _, family, word = line.split()
    q = ([0x38,0xa8,0x58,0x07,0x85,0x43,0xa4,0x52] if int(family)<=10
         else [0x38,0xc8,0xa8,0x07,0xc1,0x45,0x32,0x16])
    w = list(map(int,word))
    red = {(i,j) for i,j in combinations(range(25),2) if q[w[i]]>>w[j]&1}
    tri = sum((a,b) in red and (b,c) in red and (a,c) in red
              for a,b,c in combinations(range(25),3))
    ap = sum(not any(p in red for p in
                     ((a,k),(b,k),(b,j),(c,j),(c,i),(d,i),(d,h),(e,h),(e,g),(f,g)))
             for a,b,c,d,e,f,g,h,i,j,k in combinations(range(25),11))
    print("red edges (1-based)", [(i+1,j+1) for i,j in sorted(red)])
    print("independent census:", comb(25,3), tri, comb(25,11), ap)
    assert tri == ap == 0
```
