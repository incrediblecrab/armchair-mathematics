```python
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

# In an AP11-free blue graph, alternately remove the leftmost remaining
# predecessor in every column and the rightmost remaining successor in
# every row. An edge surviving nine rounds extends backwards through the
# nine removed witnesses to an AP11 starting at its smallest vertex.
# Round t removes at most 25-t edges. Thus red has >=120 edges, while
# each red degree is <=10. At least 15 vertices have red degree 10.
n = 25
blue_cap = sum(n-t for t in range(1,10))
red_floor = comb(n,2)-blue_cap
print("necessary bounds: blue <=", blue_cap, "red >=", red_floor,
      "total red degree deficit <=", 10*n-2*red_floor, flush=True)

# The one-path near miss has only five distinct neighbourhoods. Exhaust
# the entire C5-homomorphic case, not just repairs or one starting order.
# Saturate all host C5 edges. In BLUE type order 0-1-2-3-4-0, each
# consecutive type pair is a clique, so its weights sum to <=10.
# The five pair sums total 50: all equal 10, forcing every weight to be 5.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;

using Clock=chrono::steady_clock;
Clock::time_point deadline;
unsigned char word[25], tripleword[15];
vector<unsigned char> good;
int cnt[5]={}, D[5][5], idx[1024], masks, firstwalk[5];
long long goodtriples=0, partial[26]={}, full=0, byfirst[5]={};
bool timeout_=false, found=false;
bool trans[252][252]={};

bool ap11(const unsigned char* w,int n,bool triple){
    int L[25]={},H[25]={};
    for(int d=1;d<n;d++){
        for(int i=0,j=d;j<n;i++,j++){
            int u=w[i],v=w[j],delta=abs(u-v);
            bool b=delta<=1 || (!triple && delta==4);
            int l=L[i],h=H[i+1];
            L[i]=b?max(l,1+h):l;
            H[i]=b?max(h,1+l):h;
            if(L[i]>=10)return true;
        }
    }
    return false;
}
int prefstep(int state,int x){return 3*state+1+x;}
bool triples(int k,int a,int b,int c,int state,int pm,int qm,int plen,int qlen){
    if(k==15){
        if(ap11(tripleword,15,true))return false;
        goodtriples++;
        trans[idx[pm]][idx[qm]]=true;
        good[state]=1;
        return true;
    }
    bool ok=false;
    if(a<5){
        tripleword[k]=0;
        ok|=triples(k+1,a+1,b,c,prefstep(state,0),pm|(1<<plen),qm,plen+1,qlen);
    }
    if(b<5){
        tripleword[k]=1;
        ok|=triples(k+1,a,b+1,c,prefstep(state,1),pm,qm|(1<<qlen),plen+1,qlen+1);
    }
    if(c<5){
        tripleword[k]=2;
        ok|=triples(k+1,a,b,c+1,prefstep(state,2),pm,qm,plen,qlen+1);
    }
    good[state]=ok;
    return ok;
}
void dfs(int k,array<int,5> st,int distinct){
    partial[k]++;
    if((partial[k]&32767)==0 && Clock::now()>deadline)timeout_=true;
    if(timeout_ || found)return;
    if(k==25){
        full++;
        if(!ap11(word,k,false)){
            found=true;
            printf("WITNESS ");
            for(int i=0;i<k;i++)printf("%d",word[i]);
            printf("\n");fflush(stdout);
        }
        return;
    }
    for(int x=0;x<5;x++){
        if(cnt[x]==5 || (k==0 && x!=0))continue;
        // Rotate the first type to 0; reflect so the next distinct type is 1 or 2.
        if(distinct==1 && x>2)continue;
        auto ns=st;
        bool ok=true;
        for(int z=0;z<5;z++)if(D[z][x]>=0){
            ns[z]=prefstep(st[z],D[z][x]);
            if(!good[ns[z]]){ok=false;break;}
        }
        if(!ok)continue;
        word[k]=x;
        if(k>=13 && k<24 && ap11(word,k+1,false))continue;
        int nd=distinct+(cnt[x]==0);
        cnt[x]++;
        dfs(k+1,ns,nd);
        cnt[x]--;
        if(timeout_ || found)return;
    }
}
int main(){
    deadline=Clock::now()+chrono::seconds(230);
    int power=1,total=1;
    for(int i=1;i<=15;i++){power*=3;total+=power;}
    good.assign(total,0);
    for(int m=0;m<1024;m++)if(__builtin_popcount(m)==5)idx[m]=masks++;
    triples(0,0,0,0,0,0,0,0,0);
    int arcs=0;
    for(auto &row:trans)for(bool v:row)arcs+=v;
    long long closed=0;
    for(int start=0;start<252;start++){
        array<long long,252> p={};
        p[start]=1;
        for(int k=0;k<5;k++){
            array<long long,252> q={};
            for(int i=0;i<252;i++)if(p[i])for(int j=0;j<252;j++)
                if(trans[i][j])q[j]+=p[i];
            p=q;
        }
        closed+=p[start];
    }
    printf("balanced projected triples 756756, AP11-free %lld; compatible pair patterns %d/63504; directed closed five-walks %lld\n",goodtriples,arcs,closed);
    fflush(stdout);
    for(int z=0;z<5;z++)for(int x=0;x<5;x++){
        int d=(x-z+5)%5;
        D[z][x]=d==4?0:d==0?1:d==1?2:-1;
    }
    if(closed)dfs(0,{},0);
    printf("DFS nodes by prefix size:");
    for(long long v:partial)printf(" %lld",v);
    printf("\nfull orders tested %lld; timed out %d; witness %d; exhaustive exclusion %d\n",
           full,int(timeout_),int(found),int(!timeout_&&!found));
}
'''
with TemporaryDirectory() as d:
    p = Path(d)
    source = p / "order.cpp"
    exe = p / "order"
    source.write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc, "-O3", "-std=c++17", str(source), "-o", str(exe)], check=True)
    out = subprocess.check_output([str(exe)], text=True, timeout=250)
print(out, flush=True)

for line in out.splitlines():
    if not line.startswith("WITNESS "):
        continue
    w = list(map(int, line.split()[1]))
    assert len(w) == 25 and all(w.count(i) == 5 for i in range(5))
    V = range(25)
    red = {(i,j) for i,j in combinations(V,2) if (w[i]-w[j]) % 5 in (2,3)}
    tri = sum((a,b) in red and (a,c) in red and (b,c) in red
              for a,b,c in combinations(V,3))
    ap = sum(not any(e in red for e in
                     ((a,k),(b,k),(b,j),(c,j),(c,i),(d,i),(d,h),(e,h),(e,g),(f,g)))
             for a,b,c,d,e,f,g,h,i,j,k in combinations(V,11))
    print("red edges (1-based)", [(i+1,j+1) for i,j in sorted(red)])
    print("independent census:", comb(25,3), tri, comb(25,11), ap)
    assert tri == ap == 0
```
